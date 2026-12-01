# Laporan Perjalanan Optimasi Solver N-Queens Kasus *Holes* (`bruteforce-holes.cpp` hingga `holes-swar-d4-algx.cpp`)

**Titik Awal:** [`Solver/example/bruteforce-holes.cpp`](../../example/bruteforce-holes.cpp) — *Brute-Force* Permutasi (`std::next_permutation`)  
**Solver Champion Akhir:** [`Solver/holes/holes-swar-d4-algx.cpp`](../../holes/holes-swar-d4-algx.cpp) — **Unified 64-bit SWAR Bidirectional Bitmask Algorithm X + 8-Way $D_4$-Orbit Search**

---

## 1. Ringkasan Eksekutif

Laporan ini mendokumentasikan perjalanan lengkap rekayasa algoritma dan sistem untuk menyelesaikan masalah **N-Queens Kasus *Holes*** (`solveHoles(int n, const std::vector<std::string>& grid)`, $N \le 12$) pada target WebAssembly (`em++ -O2 -std=c++17`, `wasm32`) — mulai dari solver contoh *brute-force* paling dasar hingga solver akhir **SWAR D4-AlgX** yang dioptimalkan secara bersamaan untuk **kecepatan CPU**, **puncak memori heap (`sbrk`)**, **memori statis (`.data`/`.bss`)**, dan **keamanan *stack* 64 KB**, dengan kepatuhan penuh terhadap 5 Aturan Kompetisi (*Syarat Kode Program*) dan paritas solusi 100%.

Seluruh angka pada laporan ini diukur secara langsung pada *harness* WASM yang sama ([`scripts/bench-holes.mjs`](../../../scripts/bench-holes.mjs), 36 kasus uji deterministik $N = 4 \dots 12$ yang mencakup 27 kasus *mirror* resmi + 9 kasus *stress* $N=12$ kosong/ultra-sparse/transisi/asimetris/UNSAT).

| Metrik Utama | Titik Awal (`example/bruteforce-holes`) | Backtracking Bitmask (`normal/backtracking-bitmask`) | Baseline Holes (`holes/holes-bitmask-algx`) | Champion Akhir (`holes/holes-swar-d4-algx`) | Peningkatan Total (vs Awal / vs Baseline) |
|---|---:|---:|---:|---:|---:|
| **Total CPU 36 kasus (`total_min_ms`)** | `55.820,97 ms` (55,82 dtk) | `32,15 ms` | `20,89 ms` | **`5,94 ms`** (`5,88 ms` di `main`) | **`9.398x`** / **`3,52x`** |
| **Mirror 27 kasus resmi (`official27_ms`)** | `10.045,05 ms` (10,05 dtk) | `4,00 ms` | `2,63 ms` | **`1,25 ms`** (`1,23 ms` di `main`) | **`8.066x`** / **`2,11x`** |
| **$N=12$ papan kosong (`n12_h0`, 14.200 sol)** | `9.090,09 ms` | `7,76 ms` | `2,17 ms` | **`1,02 ms`** | **`8.921x`** / **`2,13x`** |
| **$N=12$ 1 lubang (`n12_h1_ultra`, 12.561 sol)** | `8.886,23 ms` | `7,70 ms` | `6,80 ms` | **`1,04 ms`** | **`8.569x`** / **`6,56x`** |
| **$N=12$ sparse (`n12_sparse`, $H=17$, 3.154 sol)** | `5.188,43 ms` | `3,19 ms` | `2,03 ms` | **`0,92 ms`** | **`5.658x`** / **`2,22x`** |
| **$N=12$ dense (`n12_dense`, $H=95$, 1 sol)** | `1.843,89 ms` | `0,004 ms` | `0,005 ms` | **`0,004 ms`** | **`460.973x`** / **`1,25x`** |
| **$N=12$ UNSAT lolos Hall (`n12_h62_unsat`)** | `2.000,70 ms` | `0,045 ms` | `0,007 ms` | **`0,007 ms`** | **`285.814x`** / `1,00x` |
| **Total heap dinamis 36 kasus (`total_heap_kb`)** | `3.352 KB` | `6.460 KB` *(bug NRVO)* | `3.580 KB` *(spill)* | **`3.100 KB`** *(lantai 0 B bantu)* | **`-252 KB`** / **`-480 KB`** (`-52%` vs Bitmask) |
| **Puncak heap 1 kasus (`max_heap_kb`)** | `968 KB` | `1.908 KB` | `1.088 KB` | **`940 KB`** | **`-28 KB`** / **`-148 KB`** (`-51%` vs Bitmask) |
| **Keamanan *stack* 64 KB (`-sSTACK_SIZE=65536`)** | LULUS | LULUS | **GAGAL (`42/42`)** | **LULUS (`0/42`, ~35 KB)** | **Bebas *overflow*, margin ~29 KB** |
| **Memori statis `.data`/`.bss` tambahan** | `0 B` | `0 B` | `0 B` | **`0 B`** (`272 B` `.rodata` stdlib) | **Patuh Aturan 3** |

Grafik interaktif perjalanan lengkap: [`optimization-progress.html`](optimization-progress.html) (HTML mandiri luring, dapat dibuka langsung di peramban).  
Data mentah seluruh pengukuran & skrip pembuat grafik: [`benchmark-results.json`](benchmark-results.json), [`render_charts.py`](render_charts.py).

---

## 2. Karakteristik Masalah *Holes* dan Batasan Lingkungan WASM ($N \le 12$)

Pada varian **Holes** (*Blocked $n$-Queens*), sejumlah sel bertanda `'H'` tidak boleh ditempati ratu, tetapi **serangan ratu tetap menembus lubang** sepanjang baris, kolom, dan diagonal. Secara teoretis, varian ini bersifat **NP-complete** sekaligus **`#P`-complete** (Gent et al., 2017, *JAIR*, Corollary 38), dan solver wajib mengembalikan **seluruh** konfigurasi valid dalam format `std::vector<std::vector<int>>`.

Pada lingkungan evaluasi WebAssembly (`N <= 12`), ada tiga realitas teknis utama yang menentukan arsitektur optimal (dirangkum dari [`Solver/docs/literature_review.md`](../literature_review.md)):

1. **Dominasi Faktor Konstanta & Materialisasi Output:** Di $N \le 12$, metode dengan pemangkasan pohon besar (seperti DLX pointer atau MRV berbasis array) sering kali **kalah cepat** dibandingkan bitmask sederhana apabila biaya per-node terlalu mahal. Selain itu, membangun 14.200 objek `std::vector<int>` sendiri sudah memakan `~0,20 ms` dan `~940 KB` heap (`3.100 KB` melintasi 36 kasus uji).
2. **Perilaku `sbrk(0)` di Emscripten:** Alokator Emscripten tidak mengembalikan memori yang sudah dibebaskan ke host. Akibatnya, **setiap alokasi heap sementara**, **penggandaan kapasitas vektor (`push_back` tanpa `reserve`)**, maupun **kegagalan NRVO** (*Named Return Value Optimization*) menaikkan skor memori secara permanen.
3. **Batas *Stack* 64 KB & 5 Aturan Kompetisi:** Lingkungan juri dapat memakai ukuran *stack* baku Emscripten **64 KB** (dengan `-O2` tanpa *overflow check* sehingga *overflow* merusak memori secara diam-diam). Selain itu, kode wajib patuh pada 5 aturan ketat: (1) tanpa *override* `operator new`/`malloc`, (2) tanpa `#line`, (3) tanpa variabel global atau buffer `static` mutable (`0 B` `.data`/`.bss`), (4) hanya *header* standar C++ dan `"nqueens.h"` (tanpa `<emscripten/...>` atau SIMD intrinsik), serta (5) tanpa tabel penempatan/orbit $D_4$ pra-hitung.

---

## 3. Perjalanan Lengkap Evolusi Algoritma (Fase 1 hingga Fase 5)

### Ringkasan 13 Tonggak Utama (*Brute-Force* hingga `SWAR D4-AlgX`)

| Fase | Solver / Tonggak Algoritma | Total 36 Kasus (`min_ms`) | Percepatan vs *Brute-Force* | Mirror 27 Kasus (`ms`) | Total Heap 36 Kasus (`KB`) | Puncak Heap (`KB`) | Stack 64 KB |
|---|---|---:|---:|---:|---:|---:|---|
| Fase 1 | `example/bruteforce-holes.cpp` (*Brute-Force* Permutasi) | `55.820,97` | `1x` | `10.045,05` | `3.352` | `968` | LULUS |
| Fase 1 | `normal/permutation-bruteforce.cpp` (Permutasi + Cek Bitmask) | `53.669,94` | `1,04x` | `10.107,12` | `3.352` | `968` | LULUS |
| Fase 2 | `normal/backtracking-mrv.cpp` (MRV Array $O(N^2)$) | `257,88` | `216x` | `25,86` | `6.460` | `1.908` | LULUS |
| Fase 2 | `normal/dlx-exact-cover.cpp` (Knuth DLX Pointer) | `186,52` | `299x` | `17,63` | `6.932` | `1.936` | LULUS |
| Fase 2 | `normal/backtracking-iterative.cpp` (Iteratif Stack Heap) | `181,61` | `307x` | `24,22` | `6.460` | `1.908` | LULUS |
| Fase 2 | `normal/backtracking-naive.cpp` (Rekursif Array) | `173,13` | `322x` | `23,14` | `6.460` | `1.908` | LULUS |
| Fase 3 | `normal/backtracking-bitmask.cpp` (Richards/Somers Bitmask) | `32,15` | `1.736x` | `4,00` | `6.460` | `1.908` | LULUS |
| Fase 4 | `holes/holes-bitmask-algx.cpp` (Baseline Adaptif 3-Regime) | `20,89` | `2.672x` | `2,63` | `3.580` | `1.088` | **GAGAL (42/42)** |
| Fase 5 (R1) | **8-Way D4-Holes** (`H <= N^2/8`, `killMask` + Orbit Stack) | `11,62` | `4.802x` | `2,32` | **`3.100`** | **`940`** | LULUS |
| Fase 5 (R2) | **D4 Yao-Li Iterative** (Fixed-Stack + Unroll 3 Baris) | `9,71` | `5.751x` | `1,99` | **`3.100`** | **`940`** | LULUS |
| Fase 5 (R3) | **Unified D4 + Turbo AlgX** (AlgX + Organ-Pipe di dalam $D_4$) | `8,16` | `6.843x` | `1,72` | **`3.100`** | **`940`** | LULUS |
| Fase 5 (R4) | **64-bit SWAR-AlgX + Root Prop** (3 Register 64-bit Tanpa Loop) | `6,22` | `8.978x` | `1,32` | **`3.100`** | **`940`** | LULUS |
| **Fase 5 (R5)** | **`holes/holes-swar-d4-algx.cpp` (SWAR D4-AlgX Champion)** | **`5,94`** | **`9.398x`** | **`1,25`** | **`3.100`** | **`940`** | **LULUS (0/42)** |

---

### Fase 1: Titik Awal *Brute-Force* Permutasi (`55.820,97 ms` -> `53.669,94 ms`)

- **`Solver/example/bruteforce-holes.cpp` (`55.820,97 ms`, heap `3.352 KB`):** Membangkitkan seluruh $N!$ permutasi kolom memakai `std::next_permutation`. Setiap permutasi lengkap dicek baris demi baris terhadap lubang, lalu dicek diagonalnya dalam $O(N^2)$ (`sharedDiagonal`). Di $N=12$, algoritma ini selalu menelusuri $12! = 479.001.600$ permutasi penuh — membutuhkan **`9,09 detik`** untuk papan kosong (`n12_h0`) dan masih **`1,84 detik`** untuk papan padat 95 lubang (`n12_dense`) yang hanya memiliki 1 solusi!
- **`Solver/normal/permutation-bruteforce.cpp` (`53.669,94 ms`, heap `3.352 KB`):** Mengganti pengecekan diagonal $O(N^2)$ dengan bitmask $O(N)$, tetapi hanya mempercepat `1,04x` karena hambatan utamanya adalah ruang pencarian $\Theta(N!)$ tanpa pemangkasan parsial.
- **Catatan Memori Menarik:** Keduanya mengembalikan variabel lokal `solutions`, sehingga C++17 NRVO berjalan normal. Kelebihan `+252 KB` di atas batas bawah `3.100 KB` (`968 KB` vs `940 KB` di `n12_h0`) murni berasal dari pertumbuhan geometris `solutions.push_back()` tanpa `reserve()`.

---

### Fase 2: Lompatan ke *Backtracking* & Pelajaran Pahit Konstanta vs Memori (`257,88 ms` – `173,13 ms`)

Pemangkasan dini (*early pruning*) saat konflik diagonal atau lubang muncul di baris awal langsung meruntuhkan waktu komputasi ratusan kali lipat, sekaligus mengungkap tiga pelajaran penting:

1. **`Solver/normal/backtracking-naive.cpp` (`173,13 ms`, `322x` lebih cepat dari *brute-force*):** Rekursi baris-per-baris dengan tabel `std::vector<char>` memangkas `n12_dense` dari **`1.843,89 ms` -> `0,015 ms`** (`122.926x` lebih cepat!). Namun di papan sparse (`n12_h0`), loop array masih memakan `40,02 ms`.
2. **`Solver/normal/backtracking-iterative.cpp` (`181,61 ms`):** Memindahkan rekursi ke stack eksplisit `std::vector<Frame>` di heap justru sedikit lebih lambat dari rekursi biasa akibat *overhead* pengelolaan struktur `Frame` di memori linear WASM.
3. **`Solver/normal/backtracking-mrv.cpp` (`257,88 ms`):** Memilih baris dengan sisa kandidat terkecil (MRV, Haralick & Elliott 1980) memang memangkas waktu secara nyata pada papan asimetris dan ketat (`n12_asym_clust`: `1,892` vs `5,144 ms` = `2,72x` lebih cepat; `n12_h62_unsat`: `0,176` vs `0,429 ms` = `2,44x`), tetapi karena menghitung `available(row)` dengan loop $O(N^2)$ pada setiap node, performanya **anjlok** pada papan sparse (`n12_h0`: `71,65 ms` vs `40,02 ms`).
4. **`Solver/normal/dlx-exact-cover.cpp` (`186,52 ms`, heap `6.932 KB`):** Implementasi *Dancing Links* (Knuth 2000) menerapkan *exact cover* dua arah (baris + kolom), memangkas `n12_asym_clust` hingga `0,867 ms` (`5,93x` lebih cepat dari naif) dan `n12_h62_unsat` hingga `0,048 ms`. Namun sesuai analisis Knuth sendiri, ~14 akses pointer tersebar per *update* tautan (~50 juta akses memori di $N=12$), belum adanya pengurutan *organ-pipe*, dan alokasi arena node di heap membuatnya lambat pada papan sparse (`n12_h0 = 59,43 ms`).
5. **Bug NRVO Menggandakan Memori (`6.460–6.932 KB`):** Kelima solver di Fase 2–3 menyimpan `solutions` di dalam `struct` lalu menulis `return search.solutions;`. Di C++17, mengembalikan *member struct* **mematikan NRVO** dan memaksa penyalinan penuh seluruh `std::vector<std::vector<int>>`, melambungkan `max_heap_kb` dari `968 KB` menjadi **`1.908–1.936 KB`** (>2x lipat batas bawah!).

---

### Fase 3: Lompatan Bitmask Register (`backtracking-bitmask.cpp` -> `32,15 ms`)

**`Solver/normal/backtracking-bitmask.cpp`** (`32,15 ms`, **`5,38x` lebih cepat** dari `backtracking-naive`, **`1.736x`** dari *brute-force*) menggunakan pola bitmask geser Richards/Somers: seluruh konflik kolom dan dua diagonal disimpan dalam 3 integer 32-bit (`col`, `d1`, `d2`), dan kandidat legal baris berikutnya dihitung lewat `rowAllowed[r] & ~(col | d1 | d2)` dengan ekstraksi bit terendah `avail & -avail`.

Pohon pencariannya identik dengan `backtracking-naive`, tetapi faktor konstanta per-node turun lebih dari **5 kali lipat** (`n12_h0`: `40,02 ms` -> `7,76 ms`). Kelemahannya masih tersisa: terkena bug NRVO (`6.460 KB` heap), belum memanfaatkan simetri $D_4$, dan belum memiliki pemangkasan MRV/kolom untuk papan berlubang padat/asimetris.

---

### Fase 4: Baseline Holes Adaptif 3-Regime (`holes-bitmask-algx.cpp` -> `20,89 ms`, `3.580 KB`)

**`Solver/holes/holes-bitmask-algx.cpp`** (`20,89 ms`, **`2.672x`** dari *brute-force*, tetap dipertahankan di repositori untuk pembandingan langsung) menggabungkan:
- Jalur cepat `NormalD4` khusus untuk $H=0$ (`n12_h0`: `7,76 ms` -> `2,17 ms`),
- Pra-cek kelayakan teorema Hall (*bipartite matching* Kuhn bitmask),
- DFS bitmask geser 4-orientasi untuk papan sparse,
- **Bidirectional Bitmask Algorithm X** (mengeksekusi pohon *exact cover* Knuth murni memakai bitmask tanpa pointer DLX -> `n12_asym_clust` anjlok `0,754 ms` -> `0,112 ms`, `n12_h62_unsat` turun `0,045 ms` -> `0,007 ms`),
- Perbaikan NRVO + `solutions.reserve()`, memotong heap dari `6.460 KB` ke **`3.580 KB`**.

Namun audit sistematis mengungkap **4 kelemahan kritis** pada baseline ini:
1. **Gagal total pada *stack* 64 KB (`42/42` *stack overflow*):** `solveHoles()` mendeklarasikan `HolesSearch` (`~33 KB`) sekaligus `NormalD4` (`~35 KB`) dalam dua blok `if/else`, membuat LLVM memesan **`~68 KB`** di prolog fungsi dan langsung meledakkan *stack* baku Emscripten 64 KB.
2. **Heap *spill* `+480 KB` pada papan $N=12$ sparse:** Ketika jumlah solusi melebihi `stackSols[2048]`, solver melimpahkan sisanya ke `std::vector<Board> heapSols` yang tumbuh geometris (`n12_h1_ultra` naik menjadi `1.088 KB` vs lantai `832 KB`).
3. **Hilangnya simetri $D_4$ begitu ada 1 lubang ($H \ge 1$):** Satu lubang saja memaksa fallback ke pencarian tanpa simetri (~750 ribu node), membuat `n12_h1_ultra` (`6,803 ms`) **`3,13x` lebih lambat** daripada `n12_h0` (`2,171 ms`).
4. **Loop pemindaian $O(N)$ di `dfsAlgX()`** serta penggunaan `__builtin_*` non-portabel dan rusaknya urutan *organ-pipe* akibat *swap-with-last*.

---

### Fase 5: Evolusi Eksperimental 5 Ronde Menuju Champion (`20,89 ms` -> `5,94 ms`)

Dari baseline `holes-bitmask-algx.cpp`, dilakukan **5 ronde eksperimen terkontrol (16 build berurutan pada backend lokal)** dengan pengukuran ketat CPU, heap `sbrk`, `.data`/`.bss`, *stack* 64 KB, dan paritas solusi:

#### Ronde 1 — Terobosan Simetri $D_4$ pada Papan Berlubang (`8-Way D4-Holes`: `11,62 ms`, `3.100 KB`, Stack 64 KB LULUS)
- **Wawasan Kunci:** Setiap solusi *Holes* yang valid adalah solusi *Normal N-Queens* yang kebetulan tidak mengenai sel `'H'`. Untuk papan sparse ($H \le N^2/8$ dan $\text{minLineFree} \ge 3$), kita membangun tabel runtime 144 byte `killMask[12][12]` (bit ke-$k$ bernilai 1 jika transformasi $D_4$ ke-$k$ dari sel $(r, c)$ jatuh pada lubang).
- Pencarian kanonis $D_4$ 8-arah tetap berjalan penuh bahkan pada papan asimetris, dan penyaringan lubang dilakukan terhadap `alive` 8-bit pada `~2.106` daun kanonis.
- Karena $N \le 12$ paling banyak memiliki **`1.787` orbit fundamental** (`1.787 × 8 byte = 14 KB` dalam format `uint64_t`: 48 bit kolom + 8 bit `emitMask`), papan sparse **tidak pernah lagi meluap ke heap**!
- **Hasil:** `total_min_ms` anjlok `20,89 ms` -> **`11,62 ms`**, `n12_h1_ultra` turun `6,80 ms` -> `1,99 ms`, heap langsung menyentuh **lantai mutlak `3.100 KB`** (`0 B` heap pencarian), dan *stack* 64 KB lulus `42/42`.

#### Ronde 2 — Optimalisasi Mesin DFS $D_4$ (`D4 Yao-Li Iterative`: `9,71 ms`)
- Menerapkan pemangkasan tepi paksa (*forced-edge prune*), unrolling 3 baris bawah, serta DFS bitmask iteratif ber-*stack* tetap (Yao & Li, 2025) menurunkan `total_min_ms` ke **`9,71 ms`** (`n12_h0` = `1,59 ms`).

#### Ronde 3 — Penyatuan $D_4$ + Turbo Bidirectional Algorithm X (`Unified D4 + Turbo AlgX`: `8,16 ms`)
- **Wawasan Kunci:** Batasan tepi kanonis $D_4$ hanyalah *bitmask* awal per baris. Alih-alih memakai DFS geser baris-per-baris, menjalankan **Bidirectional Bitmask Algorithm X** (penghitung kardinalitas kolom bit-paralel `(once, twice, thrice)`, propagasi unit iteratif sampai titik tetap, *tie-breaking* Knuth *Organ-Pipe* dari tengah, dan pemangkasan geometris `rem == 2` via `r1 - r0 != c1 - c0`) langsung di dalam pencarian $D_4$ memangkas node $N=12$ $D_4$ sebesar **`3,5x`** — dari **`194.792` node** turun menjadi **`55.928` node**!
- Bahkan pada papan kosong `n12_h0`, $D_4$ + Turbo AlgX mengalahkan DFS bitmask geser murni (`1,39 ms` vs `1,59 ms`), membawa total ke **`8,16 ms`**.

#### Ronde 4 — Arsitektur 64-bit SWAR Bidirectional Algorithm X (`SWAR-AlgX`: `6,22 ms`)
- **Wawasan Kunci:** Di $N \le 12$, setiap baris hanya membutuhkan 12 bit domain kolom. Seluruh 12 domain baris dapat dikemas rapat (4 baris × 16 bit per word, dengan nilai sentinel `0x7000` untuk baris yang sudah terisi atau tidak terpakai) ke dalam **3 register 64-bit `(d0, d1, d2)`** — dan dispesialisasi secara *compile-time* menjadi **2 register `(d0, d1)` untuk $N \le 8$** (`template <bool TwoWords>`).
- Dengan tabel serangan runtime `CellAtk atk[12][12]` berukuran hanya `3,45 KB` (masuk penuh di L1 cache), operasi termahal Algorithm X berjalan **tanpa loop** dalam register:
  - Cek baris mati (semua 12 baris serentak): `~(d + 0x7FFF7FFF7FFF7FFFULL) & 0x8000800080008000ULL`
  - Cek baris paksa (popcount = 1): `y = d & (d - kOnes)`, lalu `~(y + k7FFF) & kHigh`
  - Cek baris 2-pilihan (popcount = 2): `z = y & (y - kOnes)`, lalu `~(z + k7FFF) & kHigh`
  - Kardinalitas kolom `(once, twice, thrice)`: pelipatan bitwise lintas `(d0, d1, d2)` tanpa perulangan
  - **Teorema keluar dini `rem == 2`:** Setelah cek baris mati dan baris paksa lolos saat `rem == 2`, kedua baris tersisa pasti tepat memiliki himpunan kolom bebas `{c0, c1}`, sehingga kedua penempatan valid jika dan hanya jika `r1 - r0 != c1 - c0`.
  - **Satu struktur tunggal `SwarD4AlgX`** di stack (`~35 KB` total frame, margin `~29 KB` di bawah batas 64 KB) + propagasi unit akar pra-tabel (`rootUnitProp`) dan pembangunan `atk[r][c]` hanya untuk sel aktif.
- **Hasil:** Total waktu meluncur dari `8,16 ms` -> **`6,22 ms`**.

#### Ronde 5 — Sintesis Akhir Champion (`SWAR D4-AlgX`, `holes-swar-d4-algx.cpp`: **`5,94 ms`**)
Ablasi terisolasi di WASM membuktikan lima optimasi mikro yang saling menguatkan tanpa menambah kompleksitas:
1. ***Gather* Baris-Kolom 1-Perkalian *Branchless* (`colRowsMask`):** Memampatkan 12 bit baris untuk kolom `c` dari `(d0, d1, d2)` menjadi satu *bitmask* 12-bit dengan satu perkalian 64-bit `((v * 0x0001000200040008ULL) >> 48)` (diverifikasi secara menyeluruh pada seluruh `49.152` kombinasi kolom × pola baris; menghilangkan pemanggilan fungsi bercabang 12).
2. **Instruksi Perangkat Keras `i32.ctz` & `i64.ctz` dalam ISO C++17 Murni:** Pola `popcnt32((b & (~b + 1u)) - 1u)` dikompilasi oleh LLVM/`em++ -O2` menjadi satu instruksi tunggal `i32.ctz` (dan memakai `<bit>` standar pada C++20), sambil menjaga isolasi `cb = x & (~x + 1u)` paralel dengan `colMask |= cb`.
3. **Pelipatan `rem == 1` ke dalam Blok Baris Paksa:** Karena `dfs` selalu masuk dengan `rem >= 2` dan keluar sebelum bercabang saat `rem == 2`, kondisi `rem == 1` hanya mungkin muncul setelah pengurangan `rem` pada baris paksa — menghapus cabang `if (rem == 1)` dari seluruh `~58.000` iterasi utama serta menghapus pengecekan mati `rem == 0`.
4. **Materialisasi Orbit $D_4$ Satu-Loop Tanpa `switch` (`emitD4Orbit`):** Menghilangkan tabel lompatan `switch` dan loop berulang pada papan sparse berlubang (`n12_h1_ultra`: `1,115 -> 1,037 ms`, `n12_h4_ultra`: `1,063 -> 1,009 ms`).
5. **Pengabaian Pra-Cek Hall Terbukti Matematis pada Jalur $D_4$ & Penghapusan SAC-1 di Papan Medium:** Untuk $N \le 12$, syarat `minLineFree >= 3 && H <= N^2/8` secara matematis menjamin teorema Hall selalu terpenuhi ($k(N - k + 1) \ge 2(N-1) > N^2/8$ untuk $2 \le k \le N-1$). Melepas SAC-1 dari papan medium menghilangkan *overhead* `2–5 µs` sembari mempertahankan `rootUnitProp` pra-tabel pada papan padat (`n12_dense = 0,004 ms`).

---

## 4. Rincian Seluruh 16 Build Eksperimen (Ronde 1–5)

| Tahap | Varian Algoritma | `total_min_ms` | `official27_ms` | `n12_sparse_ms` | `n12_search_ms` | `total_heap_kb` | `stack64k_ok` |
|---|---|---:|---:|---:|---:|---:|---:|
| Baseline | **Baseline (`holes-bitmask-algx.cpp`)** | `20,890` | `2,630` | `19,094` | `1,231` | `3.580` | **0 (42 gagal)** |
| R1-A | Two-Pass 4-Bit Shift | `27,839` | `3,491` | `26,221` | `1,160` | `3.100` | 1 |
| R1-B ★ | **8-Way D4-Holes** (`H <= N^2/8`) | `11,624` | `2,320` | `9,152` | `2,000` | `3.100` | 1 |
| R1-C | Wide D4-Holes (`H <= N^2/3`) | `14,157` | `2,544` | `9,918` | `3,725` | `3.100` | 1 |
| R2-A | D4 Leaf-Filter Zero-CTZ | `11,622` | `2,461` | `9,952` | `1,157` | `3.100` | 1 |
| R2-B | D4 3-Row Unroll | `10,110` | `2,066` | `8,435` | `1,218` | `3.100` | 1 |
| R2-C ★ | **D4 Yao-Li Iterative** | `9,706` | `1,988` | `8,113` | `1,165` | `3.100` | 1 |
| R3-A | D4 + Turbo AlgX (General Saja) | `9,482` | `2,006` | `8,142` | `0,899` | `3.100` | 1 |
| R3-B ★ | **Unified D4 + Turbo AlgX** | `8,157` | `1,715` | `6,845` | `0,905` | `3.100` | 1 |
| R3-C | Turbo AlgX + Batch / 4-Bit | `9,178` | `1,901` | `7,676` | `1,051` | `3.100` | 1 |
| R4-A | SWAR-AlgX Core | `6,971` | `1,444` | `5,761` | `0,839` | `3.100` | 1 |
| R4-B | SWAR-AlgX + 2-Word / Early `rem==2` | `6,225` | `1,308` | `5,157` | `0,728` | `3.100` | 1 |
| R4-C ★ | **SWAR-AlgX + Root Prop / SAC-1** | `6,218` | `1,322` | `5,169` | `0,711` | `3.100` | 1 |
| **Champion** 🏆 | **SWAR D4-AlgX (`holes-swar-d4-algx.cpp`)** | **`5,940`** | **`1,245`** | **`4,926`** | **`0,703`** | **`3.100`** | **1** |
| R5-B | SWAR D4-AlgX (`H <= N^2/9`, buf 4096) | `6,030` | `1,323` | `4,984` | `0,706` | `3.100` | 1 |
| R5-C | SWAR D4-AlgX + Split Emit / Dense SAC-1 | `6,083` | `1,288` | `5,048` | `0,705` | `3.100` | 1 |

---

## 5. Perbandingan Per-Kasus $N = 12$ (*Brute-Force* -> *Bitmask* -> *Baseline* -> `SWAR D4-AlgX`)

| Kasus | Rezim | $H$ | Solusi | `bruteforce-holes` | `backtracking-bitmask` | `holes-bitmask-algx` | **`holes-swar-d4-algx`** | Percepatan Total vs *Brute-Force* |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `n12_h0` | kosong | 0 | 14.200 | `9.090,09 ms` / `968 KB` | `7,759 ms` / `1.908 KB` | `2,171 ms` / `940 KB` | **`1,019 ms` / `940 KB`** | **`8.921x`** |
| `n12_h1_ultra` | ultra_sparse | 1 | 12.561 | `8.886,23 ms` / `876 KB` | `7,703 ms` / `1.712 KB` | `6,803 ms` / `1.088 KB` | **`1,037 ms` / `832 KB`** | **`8.569x`** (`-256 KB` vs base) |
| `n12_h4_ultra` | ultra_sparse | 4 | 9.463 | `7.418,84 ms` / `732 KB` | `5,640 ms` / `1.336 KB` | `4,774 ms` / `752 KB` | **`1,009 ms` / `624 KB`** | **`7.353x`** (`-128 KB` vs base) |
| `n12_h12_sparse` | sparse | 12 | 4.970 | `5.752,55 ms` / `364 KB` | `3,785 ms` / `696 KB` | `3,313 ms` / `392 KB` | **`0,944 ms` / `328 KB`** | **`6.094x`** (`-64 KB` vs base) |
| `n12_sparse` | sparse | 17 | 3.154 | `5.188,43 ms` / `220 KB` | `3,194 ms` / `428 KB` | `2,033 ms` / `240 KB` | **`0,917 ms` / `208 KB`** | **`5.658x`** (`-32 KB` vs base) |
| `n12_h24_trans` | transisi | 24 | 1.309 | `3.580,36 ms` / `92 KB` | `1,447 ms` / `180 KB` | `0,790 ms` / `84 KB` | **`0,463 ms` / `84 KB`** | **`7.733x`** |
| `n12_h36_trans` | transisi | 36 | 589 | `3.455,19 ms` / `44 KB` | `0,994 ms` / `80 KB` | `0,283 ms` / `36 KB` | **`0,159 ms` / `36 KB`** | **`21.731x`** |
| `n12_asym_clust` | asimetris | 36 | 108 | `3.295,63 ms` / `4 KB` | `0,754 ms` / `12 KB` | `0,112 ms` / `4 KB` | **`0,049 ms` / `4 KB`** | **`67.258x`** |
| `n12_medium` | medium | 60 | 11 | `2.234,60 ms` / `0 KB` | `0,061 ms` / `0 KB` | `0,027 ms` / `0 KB` | **`0,013 ms` / `0 KB`** | **`171.892x`** |
| `n12_h62_unsat` | UNSAT | 62 | 0 | `2.000,70 ms` / `0 KB` | `0,045 ms` / `0 KB` | `0,007 ms` / `0 KB` | **`0,007 ms` / `0 KB`** | **`285.814x`** |
| `n12_h70_unsat` | UNSAT | 70 | 0 | `2.296,33 ms` / `0 KB` | `0,031 ms` / `0 KB` | `0,008 ms` / `0 KB` | **`0,006 ms` / `0 KB`** | **`382.721x`** |
| `n12_dense` | dense | 95 | 1 | `1.843,89 ms` / `0 KB` | `0,004 ms` / `0 KB` | `0,005 ms` / `0 KB` | **`0,004 ms` / `0 KB`** | **`460.973x`** |

---

## 6. Hipotesis yang Terbukti Kalah (Jalan Buntu Terdokumentasi)

Pendekatan berikut diuji secara empiris dan ditolak karena melambat di WASM:

- ***Two-pass* DFS geser untuk menghindari spill (`R1-A`):** Menjalankan pencarian dua kali menggandakan waktu sparse (`27,84 ms`); digantikan tuntas oleh penyangga orbit $D_4$ satu lintasan.
- **Ambang dispatch $D_4$ terlalu lebar (`H <= N^2/3`, `R1-C`) atau terlalu sempit (`H <= N^2/9`, `R5-B`):** Titik potong optimal terbukti tepat di `H <= N^2/8` (`H <= 18` pada $N=12$); memperketat ke `N^2/9` justru memperlambat `n10_sparse`, `n11_sparse`, dan `n12_sparse`.
- **Menyimpan `colBits` di memori linear (`R2-A`), *stack* eksplisit untuk state SWAR 48 byte, dan pemindaian kolom dua arah saat `min >= 3`:** Biaya akses memori / pemindaian melebihi penghematan node di $N \le 12$.
- **Penghitung 4-bit `four` + unroll `rem == 3` naif (`R3-C`) dan SAC-1 akar pada papan medium (`R4-C`):** Menambah cabang dan *overhead* pemindaian di atas jalur yang sudah sangat cepat (`n12_medium` sudah selesai dalam `0,013 ms`).
- **Pemisahan paruh `0x0F`/`0xF0` pada `emitD4Orbit` parsial (`R5-C`):** Menjalankan dua loop terpisah karena >90% orbit parsial masih menyisakan bayangan langsung sekaligus transpos.

---

## 7. Verifikasi Akhir & Kepatuhan Kompetisi

- **Harness 42 kasus + benchmark 36 kasus (`node scripts/bench-holes.mjs`):** `valid=1`, `rules_ok=1`, `stack64k_ok=1 (0/42 gagal)`, `static_delta_b=272 B` (`.rodata` stdlib saja, `0 B` `.data`/`.bss`).
- **Uji stres lanjutan 223 papan:** **124.978 solusi** diverifikasi penuh di $N = 1 \dots 12$ (papan kosong, simetri 1 lubang, gagal Hall, rantai paksa, klaster asimetris, dan 200 papan acak) dengan paritas *hash* 100% terhadap referensi independen `Solver/normal/backtracking-bitmask.cpp` di bawah `-std=c++17` dan `-std=c++20` dengan `-sSTACK_SIZE=65536 -sSTACK_OVERFLOW_CHECK=2` serta verifikasi `NQ_SNAPSHOT`.
- **Build resmi proyek (`npm run build:solvers -- --native`):** Seluruh **18 solver** terkompilasi tanpa galat (`holes/holes-bitmask-algx` dan `holes/holes-swar-d4-algx` keduanya tersedia berdampingan di `Solver/dist/manifest.json`), dan `npm run typecheck` lulus bersih.
