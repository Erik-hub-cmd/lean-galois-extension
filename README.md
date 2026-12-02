# lean-galois-extension

A Lean 4 formalisation of a **Galois criterion for periodic resistor networks**, and of its application to the
Archimedean lattices 3⁴.6 (snub hexagonal), 4.8² (truncated square) and 4.6.12 (truncated trihexagonal), and to the
2-uniform tiling `[3².6²; 3.6.3.6]`. If some side polynomial of a network's Bloch determinant has a root none of whose
powers lies in the field of the conductances, then no finite sequence of local moves (Y–Δ, Δ–Y, series and parallel
reductions and splittings, dead branches, contractible loops), on the network's own torus or on any finite cover,
gives a minimal network. The obstruction depends only on the graph: it holds for **all** positive conductances
on the same graph.

This repository accompanies the paper

> Erik Ersson, *Exact two-point resistances on the snub square lattice via a hidden isoradial square lattice*
> (preprint, 2026), Appendix G: Lemma G.8, Theorem G.9 and Proposition G.10.

It extends [lean-galois-snub](https://github.com/Erik-hub-cmd/lean-galois-snub) (Theorem 3.6, the snub square), whose
source is included unchanged in `LeanGalois/`.

**For reviewers: read [`STATEMENTS.md`](STATEMENTS.md).** It lists every main theorem and every definition it depends
on, verbatim from the source (checked by a script in the CI), with a plain-language reading and the points where the
formal statement and the paper should be compared.

## Status

* Lean `v4.37.0-rc1`, Mathlib commit [`81cb93d`](https://github.com/leanprover-community/mathlib4/commit/81cb93dd9daa2d3d9cf275707da390fb66adadb0).
* `GaloisUtv/`: about 2000 lines in 9 files; `LeanGalois/`: the 20 files of lean-galois-snub. No `sorry`, no
  `native_decide`, no new axioms.
* `lake env lean AxiomsUtv.lean` prints the axioms of 70 theorems of `GaloisUtv`, and `lake env lean Axioms.lean` those
  of lean-galois-snub. Each one depends only on `propext`, `Classical.choice` and `Quot.sound`. The CI checks this on
  every push.

## Building

Install Lean with [elan](https://github.com/leanprover/elan) (the file `lean-toolchain` selects the right version), then

```sh
lake exe cache get   # download the prebuilt Mathlib files (optional but much faster)
lake build
lake env lean AxiomsUtv.lean
```

Without the Mathlib cache, `lake build` compiles the needed parts of Mathlib from source (about 25 minutes on 4 cores).
The files of this repository then take a few minutes (the 4.6.12 determinant alone about 2.5 minutes).

## What is machine-checked

* **Lemma G.8** (`LemmaB.lean`): if a Galois conjugate of `ρ` has a different absolute value, no power of `ρ` lies in
  `F`. In quadratic form (`ρ = p + qκ`) and in general form with the minimal polynomial over `F`.
* **Theorem G.9(a)** (`Sats1.lean`): for every network with conductances in `F` that is obstructed, no network reached
  by local moves with parameters in `F` and cover steps is minimal (`sats1`, on every cover `T_Λ`: `sats1_smith`), and no
  minimal network with conductances in `F` has a Bloch determinant equal to a constant times that of the network on a
  cover (`sats1_strong`).
* **Theorem G.9(b)** (`Sats2.lean`): for a network with the same graph as an obstructed network with positive
  conductances in `F`, and **arbitrary** real conductances, no network reached by the moves (with any splitting
  parameters) and cover steps is minimal (`sats2`). The key step transports a sequence of moves to the network with
  conductances in `F` (`PMove.transport`).
* **Proposition G.10** (`TruncSquare.lean`, `SnubHex.lean`, `TruncTrihex.lean`, `Small.lean`, `Graph.lean`): the exact
  Bloch determinants, the side polynomials `a u² + (2a+4)u + a` (4.8², any weight `a`), `u² − 14u + 1` (3⁴.6),
  `u² − 34u + 1` (4.6.12) and `u² + 6u + 1` (`[3².6²; 3.6.3.6]`), each on one side of the Newton polygon, the obstruction over `ℚ`, and Theorem G.9(a)–(b) for
  each of them. For 4.6.12 the 12×12 determinant is reduced to a 6×6 one by a Schur complement, proved in Lean.
* **Sanity checks** (`Sanity.lean`): `det Δ(1,1) = 0` for every network; for the minimal square and
  triangular lattices, the side with normal `(1,0)` has a rational root (only that side is computed); the edge lists
  have the right number of edges and vertex degrees.

## What is *not* formalised (hypotheses checked by hand in the paper)

1. **Lemma G.5** (side polynomials of minimal networks split into linear factors) is a hypothesis, as in
   lean-galois-snub: either `H4`/`H4deg`, or `Schrijver` (A. Schrijver, *On the uniqueness of kernels*, J. Combin.
   Theory Ser. B 55 (1992), lemma in §4) together with `Geo` (geometry of geodesic networks).
2. **Minimality** is an abstract predicate. Theorem G.9(b) also assumes `hcomb`: two networks with the same graph, the
   second with positive conductances, are minimal together. Both hypotheses are only needed for networks with positive
   conductances (`STATEMENTS.md` §4.4 shows why that matters).
3. The obstruction `Obstructed` asks for a real root; Lemma G.8 is not formalised in its separability form.
4. The edge lists of 3⁴.6, 4.6.12 and `[3².6²; 3.6.3.6]` are taken from the tiling data in the paper's ancillary files,
   with unit conductances.
5. The `k`-uniform tilings beyond `[3².6²; 3.6.3.6]` are not formalised.

## Files

| File | Contents |
| --- | --- |
| `LeanGalois/` | lean-galois-snub, unchanged (encoding, local moves, covers, the invariant, Lemma 4 machinery) |
| `GaloisUtv/LemmaB.lean` | Lemma G.8 |
| `GaloisUtv/Sats1.lean` | Theorem G.9(a) |
| `GaloisUtv/Sats2.lean` | Theorem G.9(b): skeleton, moves in normal form, transport |
| `GaloisUtv/TruncSquare.lean`, `SnubHex.lean`, `TruncTrihex.lean`, `Small.lean` | the four networks |
| `GaloisUtv/Graph.lean` | Theorem G.9 for the four networks and the snub square; the control `kNet` |
| `GaloisUtv/Sanity.lean` | sanity checks |
| `Axioms.lean`, `AxiomsUtv.lean` | `#print axioms` for the main theorems |
| `STATEMENTS.md`, `scripts/` | the statements for reviewers, and the scripts that generate and check them |

The file and theorem names follow the author's Swedish working notes (*Sats* = theorem, *gammal formulering* = old
formulation); the comments in `GaloisUtv/` are in Swedish, `STATEMENTS.md` is in English.

## License

Apache License 2.0 (the same license as Mathlib); see `LICENSE`.
To cite this code, see `CITATION.cff` (GitHub shows a "Cite this repository" button).
