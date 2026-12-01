"""Bangkitkan grafik HTML interaktif luring untuk perjalanan optimasi solver Holes N-Queens."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from chart_renderer import render_chart

data = json.loads((HERE / "benchmark-results.json").read_text(encoding="utf-8"))
journey = data["journey"]
summary = data["summary"]
per_case = data["perCase"]

# 1. Perjalanan lengkap 13 tonggak (bruteforce-holes -> SWAR D4-AlgX)
journey_cpu_pts = []
journey_heap_pts = []
for idx, r in enumerate(journey):
    journey_cpu_pts.append({
        "step": idx + 1,
        "label": r["shortName"],
        "journey_ms": r["total_min_ms"],
    })
    journey_heap_pts.append({
        "step": idx,
        "label": r["shortName"],
        "journey_heap_kb": r["total_heap_kb"],
    })

# 2. Zoom 16 build ronde eksperimen 1-5 (Baseline Bitmask AlgX -> SWAR D4-AlgX)
exp_points = []
for idx, r in enumerate(summary):
    exp_points.append({
        "step": idx,
        "label": r["shortName"],
        "total_min_ms": r["total_min_ms"],
        "official27_ms": r["official27_ms"],
    })

# 3. Perbandingan per-kasus N=12 (Bitmask -> Baseline -> 8-Way D4 -> SWAR D4-AlgX)
n12_order = [
    ("n12_h0", "H=0"),
    ("n12_h1_ultra", "H=1"),
    ("n12_h4_ultra", "H=4"),
    ("n12_h12_sparse", "H=12"),
    ("n12_sparse", "H=17"),
    ("n12_h24_trans", "H=24"),
    ("n12_h36_trans", "H=36"),
    ("n12_asym_clust", "Asym36"),
    ("n12_medium", "H=60"),
    ("n12_h62_unsat", "U62"),
    ("n12_h70_unsat", "U70"),
    ("n12_dense", "H=95"),
]

milestone_names = [
    ("Backtracking Bitmask", "Backtracking Bitmask"),
    ("Baseline (Bitmask AlgX)", "Baseline Bitmask AlgX"),
    ("8-Way D4-Holes", "8-Way D4-Holes"),
    ("SWAR D4-AlgX", "SWAR D4-AlgX (Champion)"),
]

round_series_cpu = []
round_series_heap = []
for src_key, display_name in milestone_names:
    pts_cpu = []
    pts_heap = []
    for idx, (cid, short) in enumerate(n12_order):
        c = per_case[src_key][cid]
        pts_cpu.append({"step": idx, "label": short, "case_min_ms": c["min"]})
        pts_heap.append({"step": idx, "label": short, "case_heap_kb": c["heap"]})
    round_series_cpu.append({"name": display_name, "points": pts_cpu})
    round_series_heap.append({"name": display_name, "points": pts_heap})

# 4. Pareto CPU (log) vs Heap across all 13 journey milestones
pareto_pass = []
pareto_fail = []
for r in journey:
    pt = {"step": r["total_heap_kb"], "pareto_ms": r["total_min_ms"], "label": r["shortName"]}
    if r["stack64k_ok"]:
        pareto_pass.append(pt)
    else:
        pareto_fail.append(pt)

render_chart(
    HERE / "optimization-progress.html",
    title="Perjalanan Optimasi Holes N-Queens WASM (Brute-Force hingga SWAR D4-AlgX)",
    subtitle="36 kasus uji (N=4..12) · Emscripten -O2 -std=c++17 · percepatan 9.398x (55.821 ms -> 5,94 ms) & heap 3.100 KB (lantai 0 B bantu)",
    x_label="Tonggak Algoritma",
    metrics=[
        {
            "key": "journey_ms",
            "label": "Perjalanan Penuh CPU 36 Kasus — Skala Log (ms)",
            "type": "line",
            "unit": "ms",
            "yScale": "log",
            "xLabel": "Tonggak (1=Bruteforce .. 13=SWAR D4-AlgX)",
            "yLabel": "Total waktu min 36 kasus (ms, log)",
            "series": [{"name": "Total CPU 36 kasus (ms)", "points": journey_cpu_pts}],
        },
        {
            "key": "journey_heap_kb",
            "label": "Perjalanan Penuh Memori Heap 36 Kasus (KB)",
            "type": "bar",
            "unit": "KB",
            "xLabel": "Tonggak Algoritma",
            "yLabel": "Total delta heap sbrk (KB)",
            "series": [{"name": "Total Heap 36 kasus (KB)", "points": journey_heap_pts}],
        },
        {
            "key": "total_min_ms",
            "label": "Zoom Ronde 1-5: Total CPU 36 Kasus (ms)",
            "type": "bar",
            "unit": "ms",
            "xLabel": "Varian Algoritma (Ronde 1-5)",
            "yLabel": "Total waktu min (ms)",
            "series": [{"name": "Total 36 kasus (ms)", "points": exp_points}],
        },
        {
            "key": "official27_ms",
            "label": "Zoom Ronde 1-5: Mirror 27 Kasus Resmi (ms)",
            "type": "bar",
            "unit": "ms",
            "xLabel": "Varian Algoritma (Ronde 1-5)",
            "yLabel": "Waktu min 27 kasus resmi (ms)",
            "series": [{"name": "Mirror 27 kasus resmi (ms)", "points": exp_points}],
        },
        {
            "key": "case_min_ms",
            "label": "Per-Kasus N=12: CPU (Bitmask -> Baseline -> D4 -> SWAR)",
            "type": "bar",
            "unit": "ms",
            "xLabel": "Papan Uji N=12",
            "yLabel": "Waktu min per kasus (ms)",
            "series": round_series_cpu,
        },
        {
            "key": "case_heap_kb",
            "label": "Per-Kasus N=12: Puncak Heap (Bitmask vs Baseline vs SWAR)",
            "type": "bar",
            "unit": "KB",
            "xLabel": "Papan Uji N=12",
            "yLabel": "Delta heap sbrk (KB)",
            "series": [round_series_heap[0], round_series_heap[1], round_series_heap[3]],
        },
        {
            "key": "pareto_ms",
            "label": "Pareto CPU vs Heap (13 Tonggak; minimalkan keduanya)",
            "type": "pareto",
            "unit": "ms",
            "yScale": "log",
            "xLabel": "Total delta heap sbrk 36 kasus (KB)",
            "yLabel": "Total waktu min 36 kasus (ms, log)",
            "minimizeX": True,
            "maximizeY": False,
            "series": [
                {"name": "Aman stack 64 KB", "points": pareto_pass},
                {"name": "Overflow stack 64 KB (Baseline)", "points": pareto_fail},
            ],
        },
    ],
)
print("Rendered Indonesian journey optimization-progress.html cleanly.")
