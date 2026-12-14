# Replay of the final cubic–seventh exclusions

The mathematical proof and all branch assumptions are in
`cubic-seventh-full-proof.md`. Standard tools: C++17 compiler, Python 3.11+
and NumPy. The rational verifier uses the pinned source of Zhou's bound
formulas. Install NumPy in your preferred Python environment; then, from
this directory, use:

```sh
git clone https://github.com/zpzhou-io/iut-diophantine-2.git zhou
git -C zhou checkout d4f422356153eb9dd71490399a6a878908d0b1e5
python3 r37.py
python3 verify37-final.py
python3 check-small-cubes.py
g++ -O3 -std=c++17 seventh_adaptive.cpp -o seventh
./seventh < p13-last.in > replay-p13.out
python3 audit-additional.py p13-last.in replay-p13.out
diff -u p13-last.out replay-p13.out
```

The first verifier must leave precisely (13,7655,32) and (13,243,28)
as bounded CRT searches. The last verifier must cover four sign/base
categories and check zero surviving candidates. It is the C++ CRT scan,
not the archived stdout alone, that certifies the exhausted search.

## Rebuild the Hecke packets (slower)

Save the new outputs in place only in a fresh copy of the folder, then
repeat the checks above. Some full level-three character modules take
substantially longer than the terminal checks. Add `-march=native` if
appropriate for the host. Do not use `-DNDEBUG`.

```sh
sh rebuild-packets.sh
```

The residual prime is always excluded. For p=13 the packet records an
explicit sentinel at q=13. The subsequent signed-base replay must also
skip that coordinate; treating the sentinel as an empty set would be an
invalid exclusion.
