# What is proved: the statements, verbatim, with a plain reading

This file is for reviewers. **You do not need to read any proofs.** Lean's kernel has checked them. The build has no
`sorry`, and `AxiomsUtv.lean` shows that every theorem below depends only on `propext`, `Classical.choice` and
`Quot.sound`. What Lean cannot check is whether the *definitions and statements* mean what the paper means, and that
is what this file is for. Every Lean block below is copied verbatim from the source by `scripts/make_statements.py`,
and the CI checks with `scripts/check_statements.py` that regenerating this file from the source gives no diff.

**Reference.** Erik Ersson, *Exact two-point resistances on the snub square lattice via a hidden isoradial square
lattice* (preprint, 2026; draft `main_v13`), Appendix G:

| Paper (draft v13) | Here |
| --- | --- |
| Lemma G.7 (side polynomials on covers) | taken from `lean-galois-snub` (`specPoly_liftX`, the invariant `Obstructed` is preserved by cover steps) |
| Lemma G.8 (Galois conjugate of different absolute value) | `quad_pow_not_mem`, `pow_not_mem_of_conj`, `pow_not_mem_of_real_conj` (§2) |
| Theorem G.9(a) (general criterion, conductance level) | `sats1`, `sats1_strong`, `sats1_smith` (§3) |
| Theorem G.9(b) (the obstruction depends only on the graph) | `sats2` (§4) |
| Proposition G.10 (3⁴.6, 4.8², 4.6.12) and the 2-uniform `[3².6²; 3.6.3.6]` | §5, §6 |
| Lemma G.5 (side polynomials of minimal networks split) | a **hypothesis** (`H4`/`H4deg`, or `Schrijver` + `Geo`), as in `lean-galois-snub` |

The folder `LeanGalois/` is an unchanged copy of the source of
[lean-galois-snub](https://github.com/Erik-hub-cmd/lean-galois-snub) (Theorem 3.6 for the snub square). Its encoding is
described in that repository's README and is not repeated here. The new code is in `GaloisUtv/`. The file and theorem
names follow the Swedish working notes: *Sats* = theorem, *Lemma B* = Lemma G.8.

Questions for a reviewer are marked **[check]**.

## 1. Encoding (from `lean-galois-snub`)

A network is a number `n` of vertices in a fundamental domain and a list of edges `⟨src, tgt, shift, cond⟩`. The edge
joins `src` in cell 0 to `tgt` in cell `shift ∈ ℤ²`. `Net.specPoly G = det Δ_G` is the Bloch determinant in the Laurent
polynomial ring `LP2 ℝ = ℝ[ℤ²]` (`mono (1,0) = X`, `mono (0,1) = Z`, `single v a = a·X^v₁Z^v₂`).
`faceAt n k P` is the part of `P` on the line `⟨n, v⟩ = k`, and `IsTop n k P` says that this line is a supporting line
(all exponents have `⟨n, v⟩ ≤ k`). The obstruction invariant is:

```lean
def Obstructed (F : Subfield ℝ) (P : LP2 ℝ) : Prop :=
  ∃ n : ℤ × ℤ, n ≠ 0 ∧ ∃ k : ℤ, IsTop n k P ∧ faceAt n k P ≠ 0 ∧
    ∃ x z : ℝˣ, evP x z (faceAt n k P) = 0 ∧
      ∀ s : ℤ × ℤ, s ≠ 0 → dot n s = 0 → chi x z s ∉ F
```
<sub>`LeanGalois/Obstruct.lean`</sub>

**Plain reading:** some side of the Newton polygon of `P` (outer normal `n`, level `k`) has a nonzero side polynomial
with a real zero `(x, z)` at which no monomial `x^s₁ z^s₂` along the side (`s ≠ 0`, `⟨n, s⟩ = 0`) takes a value in `F`.
For a side polynomial `q(u)` in `u = z^s₀` this says: `q` has a real root `ρ` with `ρ^j ∉ F` for all `j ≠ 0`.

**[check]** `Obstructed` asks for a **real** root. Theorem G.9(a) allows any root; all applications here have real
roots.

## 2. Lemma G.8 (`GaloisUtv/LemmaB.lean`)

```lean
theorem quad_pow_not_mem {κ p q : ℝ} (hp : p ∈ F) (hq : q ∈ F) (hD : κ ^ 2 ∈ F)
    (hκF : κ ∉ F) (habs : |p + q * κ| ≠ |p - q * κ|) {m : ℕ} (hm : m ≠ 0) :
    (p + q * κ) ^ m ∉ F
```
<sub>`GaloisUtv/LemmaB.lean`</sub>

```lean
theorem quad_zpow_not_mem {κ p q : ℝ} (hp : p ∈ F) (hq : q ∈ F) (hD : κ ^ 2 ∈ F)
    (hκF : κ ∉ F) (habs : |p + q * κ| ≠ |p - q * κ|) {j : ℤ} (hj : j ≠ 0) :
    (p + q * κ) ^ j ∉ F
```
<sub>`GaloisUtv/LemmaB.lean`</sub>

**Plain reading:** for `ρ = p + qκ` with `p, q, κ² ∈ F`, `κ ∉ F` and `|p + qκ| ≠ |p − qκ|` (the conjugate has a
different absolute value), no power `ρ^m` (`m ≥ 1`), and no integer power `ρ^j` (`j ≠ 0`), lies in `F`. This is the case
used for all quadratic side polynomials below.

```lean
theorem pow_not_mem_of_conj (ρ : ℝ) (ρ' : ℂ)
    (hρ' : (minpoly F ρ).eval₂ ((algebraMap ℝ ℂ).comp F.subtype) ρ' = 0)
    (habs : ‖ρ'‖ ≠ |ρ|) {m : ℕ} (hm : m ≠ 0) : ρ ^ m ∉ F
```
<sub>`GaloisUtv/LemmaB.lean`</sub>

```lean
theorem pow_not_mem_of_real_conj (ρ ρ' : ℝ)
    (hρ' : (minpoly F ρ).eval₂ F.subtype ρ' = 0) (hne : ρ' ≠ ρ) (hsign : 0 < ρ * ρ')
    {m : ℕ} (hm : m ≠ 0) : ρ ^ m ∉ F
```
<sub>`GaloisUtv/LemmaB.lean`</sub>

**Plain reading:** the general form of Lemma G.8. If a root `ρ'` in `ℂ` of the minimal polynomial of `ρ` over `F` has
`|ρ'| ≠ |ρ|`, then `ρ^m ∉ F` for `m ≥ 1`. The second statement is the "in particular" of Lemma G.8: a second real root
of the same sign. Separability (that such a second root exists for an irreducible factor of degree ≥ 2) is **not**
formalised; the conjugate is given explicitly in every application.

## 3. Theorem G.9(a), the conductance level (`GaloisUtv/Sats1.lean`)

```lean
def InF (G : Net ℝ) : Prop := ∀ e ∈ G.edges, e.cond ∈ F
```
<sub>`GaloisUtv/Sats1.lean`</sub>

The step "obstructed ⇒ not minimal" (Lemma G.5 together with Lemma G.7) is the hypothesis `NotMin`. It is derived in
two ways from hypotheses that are the same as in `lean-galois-snub`:

```lean
theorem notMin_of_H4 (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, IsMinimal G → ¬ TwoDirections G → G.edges = []) :
    ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G
```
<sub>`GaloisUtv/Sats1.lean`</sub>

```lean
theorem notMin_of_geo (IsMinimal IsGeodesic : Net ℝ → Prop)
    (Schrijver : ∀ G, IsMinimal G → ∃ G', Relation.ReflTransGen (LocalMove F) G G' ∧ IsGeodesic G')
    (Geo : ∀ G, IsGeodesic G → HasZigzags G) :
    ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G
```
<sub>`GaloisUtv/Sats1.lean`</sub>

`SideSplits G` is the conclusion of Lemma G.5: every side polynomial of `det Δ_G` with at least two monomials is
`c · monomial · ∏ (α + ε β u)` with `α, β` products of conductances of `G`. `H4deg` covers the degenerate case.
`Schrijver` is the cited lemma of Schrijver (1992, §4); `Geo` is the plane geometry of geodesic networks. Both are as in
`lean-galois-snub`.

```lean
theorem sats1 (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (G₀ : Net ℝ) (hG₀F : InF F G₀) (hobs : Obstructed F G₀.specPoly)
    (G : Net ℝ)
    (hreach : Relation.ReflTransGen (fun G G' => LocalMove F G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G
```
<sub>`GaloisUtv/Sats1.lean`</sub>

**Plain reading (Theorem G.9(a), first statement):** if `G₀` has conductances in `F` and is obstructed, then no network
reached from `G₀` by finitely many local moves with parameters in `F` (`LocalMove F`, all moves (M), from
`lean-galois-snub`) and cover steps (`CoverStep`: lifting `X ↦ X^d`, and a change of basis of `ℤ²`) is minimal.

```lean
theorem sats1_strong (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (G₀ : Net ℝ) (hobs : Obstructed F G₀.specPoly)
    (Gc : Net ℝ) (hcov : Relation.ReflTransGen CoverStep G₀ Gc)
    (G' : Net ℝ) (hG'F : InF F G') (c : ℝ) (hc : c ≠ 0) (hdet : G'.specPoly = C c * Gc.specPoly) :
    ¬ IsMinimal G'
```
<sub>`GaloisUtv/Sats1.lean`</sub>

**Plain reading (Theorem G.9(a), second statement):** let `Gc` be `G₀` on a cover. No network `G'` with conductances in
`F` and `det Δ_{G'} = c · det Δ_{Gc}`, `c ≠ 0`, is minimal.

**[check]** The paper says "a constant multiple"; here the constant is exact (no extra monomial factor), which is
slightly weaker.

```lean
theorem sats1_smith (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (G₀ : Net ℝ) (hG₀F : InF F G₀) (hobs : Obstructed F G₀.specPoly)
    (G : Net ℝ) (hG : Relation.ReflTransGen (fun G G' => LocalMove F G G' ∨ CoverStep G G') G₀ G)
    (Λ : Submodule ℤ (ℤ × ℤ)) (hΛ : Module.finrank ℤ Λ = 2) :
    ∃ φ : ℤ × ℤ ≃+ ℤ × ℤ, ∃ d₁ d₂ : ℕ, ∃ _ : NeZero d₁, ∃ _ : NeZero d₂,
      (∀ v, v ∈ Λ ↔ ∃ x y : ℤ, v = φ (d₁ * x, d₂ * y)) ∧ ¬ IsMinimal (G.coverSmith φ d₁ d₂)
```
<sub>`GaloisUtv/Sats1.lean`</sub>

**Plain reading:** for every sublattice `Λ ⊆ ℤ²` of rank 2, the network on `T_Λ` (constructed via Smith normal form,
as in `lean-galois-snub`) reached by the moves is not minimal.

## 4. Theorem G.9(b), the graph level (`GaloisUtv/Sats1.lean`, `GaloisUtv/Sats2.lean`)

### 4.1 The skeleton and the moves

```lean
def Edge.sk {n : ℕ} (e : Edge n ℝ) : Edge n Unit := ⟨e.src, e.tgt, e.shift, ()⟩
```
<sub>`GaloisUtv/Sats2.lean`</sub>

```lean
def Net.skel (G : Net ℝ) : Net Unit := ⟨G.n, G.edges.map Edge.sk⟩
```
<sub>`GaloisUtv/Sats2.lean`</sub>

**Plain reading:** the skeleton is the network with the conductances forgotten (vertices, edges with their ends and
shifts, in order). "The underlying graph" in Theorem G.9(b) is read as the skeleton.

```lean
def ordEdge {n : ℕ} (S : ℝ) (a b : StarArm n ℝ) : Edge n ℝ :=
  ⟨a.tgt, b.tgt, b.shift - a.shift, a.cond * b.cond / S⟩
```
<sub>`GaloisUtv/Sats2.lean`</sub>

```lean
def mesh2 {n : ℕ} (rest : List (Edge n ℝ)) (a b : StarArm n ℝ) : Net ℝ :=
  ⟨n, rest ++ [ordEdge (a.cond + b.cond) a b]⟩
```
<sub>`GaloisUtv/Sats2.lean`</sub>

```lean
def mesh3 {n : ℕ} (rest : List (Edge n ℝ)) (a b c : StarArm n ℝ) : Net ℝ :=
  ⟨n, rest ++ [ordEdge (a.cond + b.cond + c.cond) a b, ordEdge (a.cond + b.cond + c.cond) a c,
    ordEdge (a.cond + b.cond + c.cond) b c]⟩
```
<sub>`GaloisUtv/Sats2.lean`</sub>

```lean
inductive PMove (S : Set ℝ) : Net ℝ → Net ℝ → Prop
  | perm (n : ℕ) (E E' : List (Edge n ℝ)) (h : E.Perm E') : PMove S ⟨n, E⟩ ⟨n, E'⟩
  | rev (n : ℕ) (e : Edge n ℝ) (rest : List (Edge n ℝ)) : PMove S ⟨n, e :: rest⟩ ⟨n, e.rev :: rest⟩
  | relabel (n : ℕ) (σ : Equiv.Perm (Fin n)) (E : List (Edge n ℝ)) :
      PMove S ⟨n, E⟩ ⟨n, E.map (Edge.relabel σ)⟩
  | parallel (n : ℕ) (u v : Fin n) (s : ℤ × ℤ) (c₁ c₂ : ℝ) (rest : List (Edge n ℝ)) :
      PMove S ⟨n, ⟨u, v, s, c₁⟩ :: ⟨u, v, s, c₂⟩ :: rest⟩ ⟨n, ⟨u, v, s, c₁ + c₂⟩ :: rest⟩
  | parallelSplit (n : ℕ) (u v : Fin n) (s : ℤ × ℤ) (c c₁ c₂ : ℝ) (rest : List (Edge n ℝ))
      (hc : c₁ + c₂ = c) (h1 : c₁ ∈ S) (h2 : c₂ ∈ S) :
      PMove S ⟨n, ⟨u, v, s, c⟩ :: rest⟩ ⟨n, ⟨u, v, s, c₁⟩ :: ⟨u, v, s, c₂⟩ :: rest⟩
  | addLoop (n : ℕ) (u : Fin n) (c : ℝ) (hc : c ∈ S) (E : List (Edge n ℝ)) :
      PMove S ⟨n, E⟩ ⟨n, ⟨u, u, 0, c⟩ :: E⟩
  | removeLoop (n : ℕ) (u : Fin n) (c : ℝ) (E : List (Edge n ℝ)) :
      PMove S ⟨n, ⟨u, u, 0, c⟩ :: E⟩ ⟨n, E⟩
  /-- Död gren: en nod av grad 1 tas bort. -/
  | star1 (n : ℕ) (rest : List (Edge n ℝ)) (a : StarArm n ℝ) (ha : a.cond ≠ 0) :
      PMove S (starNet rest ![a]) ⟨n, rest⟩
  | unstar1 (n : ℕ) (rest : List (Edge n ℝ)) (a : StarArm n ℝ) (ha : a.cond ≠ 0) (haS : a.cond ∈ S) :
      PMove S ⟨n, rest⟩ (starNet rest ![a])
  /-- Serie: en nod av grad 2 tas bort. -/
  | star2 (n : ℕ) (rest : List (Edge n ℝ)) (a b : StarArm n ℝ) (hS : a.cond + b.cond ≠ 0) :
      PMove S (starNet rest ![a, b]) (mesh2 rest a b)
  | unstar2 (n : ℕ) (rest : List (Edge n ℝ)) (a b : StarArm n ℝ) (hS : a.cond + b.cond ≠ 0)
      (haS : a.cond ∈ S) (hbS : b.cond ∈ S) :
      PMove S (mesh2 rest a b) (starNet rest ![a, b])
  /-- Y→Δ. -/
  | star3 (n : ℕ) (rest : List (Edge n ℝ)) (a b c : StarArm n ℝ)
      (hS : a.cond + b.cond + c.cond ≠ 0) :
      PMove S (starNet rest ![a, b, c]) (mesh3 rest a b c)
  /-- Δ→Y. -/
  | unstar3 (n : ℕ) (rest : List (Edge n ℝ)) (a b c : StarArm n ℝ)
      (hS : a.cond + b.cond + c.cond ≠ 0) (haS : a.cond ∈ S) (hbS : b.cond ∈ S) (hcS : c.cond ∈ S) :
      PMove S (mesh3 rest a b c) (starNet rest ![a, b, c])
```
<sub>`GaloisUtv/Sats2.lean`</sub>

**Plain reading:** the moves (M) in normal form, for arbitrary real conductances, with splitting parameters in `S`.
Reordering, reversing an edge and relabelling vertices are bookkeeping. `parallel`/`parallelSplit`: parallel reduction
and splitting. `addLoop`/`removeLoop`: contractible loops. `star1`/`unstar1`: a pendant edge (dead branch).
`star2`/`unstar2`: series reduction and splitting. `star3`/`unstar3`: Y→Δ and Δ→Y. `starNet rest arms` is the network
`rest` with one extra vertex (number `n`) joined by the arms; the mesh has one edge `c_i c_j / S` for each pair
`i < j`, where `S` is the sum of the arm conductances. Each move only needs its pivot to be nonzero.

**[check]** That `PMove` is the list of moves (M). Star→mesh with four or more arms is not in `PMove`; it is not one of
the moves (M).

### 4.2 Positivity

```lean
def PosR (G : Net ℝ) : Prop := ∀ e ∈ G.edges, 0 < e.cond
```
<sub>`GaloisUtv/Sats1.lean`</sub>

```lean
def Pos (F : Subfield ℝ) (G : Net ℝ) : Prop := ∀ e ∈ G.edges, 0 < e.cond ∧ e.cond ∈ F
```
<sub>`GaloisUtv/Sats2.lean`</sub>

```lean
theorem notMin_of_H4_pos (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, PosR G → IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, PosR G → IsMinimal G → ¬ TwoDirections G → G.edges = []) :
    ∀ G : Net ℝ, InF F G → PosR G → Obstructed F G.specPoly → ¬ IsMinimal G
```
<sub>`GaloisUtv/Sats1.lean`</sub>

```lean
theorem notMin_of_geo_pos (IsMinimal IsGeodesic : Net ℝ → Prop)
    (Schrijver : ∀ G, PosR G → IsMinimal G →
      ∃ G', Relation.ReflTransGen (LocalMove F) G G' ∧ IsGeodesic G')
    (Geo : ∀ G, IsGeodesic G → HasZigzags G) :
    ∀ G : Net ℝ, InF F G → PosR G → Obstructed F G.specPoly → ¬ IsMinimal G
```
<sub>`GaloisUtv/Sats1.lean`</sub>

**Plain reading:** the same final step, with Lemma G.5 (and the Schrijver citation) assumed **only for networks with
positive conductances**, as in the paper.

### 4.3 The theorem

```lean
theorem sats2 (F : Subfield ℝ) (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → PosR G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (hcomb : ∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMinimal G → IsMinimal H)
    (H₀ : Net ℝ) (hpos : Pos F H₀) (hobs : Obstructed F H₀.specPoly)
    (S : Set ℝ) (G₀ : Net ℝ) (hsk : G₀.skel = H₀.skel)
    (G : Net ℝ) (hreach : Relation.ReflTransGen (fun G G' => PMove S G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G
```
<sub>`GaloisUtv/Sats2.lean`</sub>

**Plain reading (Theorem G.9(b)):** let `H₀` have positive conductances in `F` and be obstructed. Let `G₀` have the same
skeleton as `H₀` and **arbitrary real** conductances. Then no network reached from `G₀` by moves `PMove S` (with any
splitting parameters `S`) and cover steps is minimal. The hypotheses: `NotMin` (Lemma G.5, for positive networks with
conductances in `F`), and `hcomb`: if two networks have the same skeleton and the second is positive, they are minimal
together ("whether a network is minimal depends only on the graph").

The proof transports the sequence of moves to `H₀` (`PMove.transport`, `coverStep_transport`), where all conductances
stay positive and in `F`, and applies the conductance level there.

**[check]** That `hcomb` is a fair reading of "minimality depends only on the graph". It is satisfied by the model
"the graph has a property `P` and all conductances are positive":

```lean
theorem hcomb_model (P : Net Unit → Prop) :
    ∀ G H : Net ℝ, PosR H → G.skel = H.skel →
      (P G.skel ∧ PosR G) → (P H.skel ∧ PosR H)
```
<sub>`GaloisUtv/Sats2.lean`</sub>

With `P` = "GK-minimal graph", this is the reading of the paper, and then `NotMin` is Lemma G.5. The formal statement
allows arbitrary real conductances on `G₀`; in this model a network with a non-positive conductance is never minimal, so
this generality is harmless.

### 4.4 Why positivity is needed (a control from the review)

An earlier version of `sats2` had `NotMin` and `hcomb` for all real conductances, including `0`. Those hypotheses
contradict the minimality of the triangular lattice 3⁶. `kNet 1` is 3⁶ on a torus with 4 vertices (the ten snub square
edges plus two diagonals); `kNet 0` has the same skeleton, conductance `0` on the diagonals, and the determinant of the
snub square:

```lean
def kEdges (d : ℝ) : List (Edge 4 ℝ) :=
  snubEdges (1 : ℝ) ++ [⟨0, 3, (0, -1), d⟩, ⟨1, 2, (1, 0), d⟩]
```
<sub>`GaloisUtv/Graph.lean`</sub>

```lean
theorem gammal_formulering_motsagelse (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (hcomb : ∀ G H : Net ℝ, G.skel = H.skel → IsMinimal G → IsMinimal H) :
    ¬ IsMinimal (kNet 1)
```
<sub>`GaloisUtv/Graph.lean`</sub>

```lean
theorem ny_formulering_kNet :
    let IsMin : Net ℝ → Prop := fun G => G.skel = (kNet 1).skel ∧ PosR G
    (∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMin G → IsMin H) ∧ IsMin (kNet 1)
```
<sub>`GaloisUtv/Graph.lean`</sub>

**Plain reading:** with the old hypotheses, 3⁶ would not be minimal (so they were inconsistent with GK). With the
present hypotheses this cannot be derived: the model "same skeleton as `kNet 1` and positive conductances" satisfies
`hcomb` and makes `kNet 1` minimal.

## 5. The concrete networks and their side polynomials

**[check]** Proposition G.10 gives the side polynomial "on every side". Lean computes and uses **one** side per lattice
(normal `(0,1)` for 4.8² and `[3².6²; 3.6.3.6]`, normal `(1,0)` for 3⁴.6 and 4.6.12). One obstructed side is enough for
the obstruction, so the conclusion of Proposition G.10 is not affected; the other sides are not proved here.

All conductances are `1` except `a` on two edges of `4.8²`. The edge lists of 3⁴.6, 4.6.12 and `[3².6²; 3.6.3.6]` are
taken from the tiling data of the paper's ancillary files (`uniform12.json`). `Qsub` is `ℚ` as a subfield of `ℝ`.

### 5.1 4.8², truncated square (`GaloisUtv/TruncSquare.lean`)

```lean
def truncEdges (a : K) : List (Edge 4 K) :=
  [⟨0, 1, (0, 0), 1⟩, ⟨1, 2, (0, 0), 1⟩, ⟨2, 3, (0, 0), 1⟩, ⟨3, 0, (0, 0), 1⟩,
   ⟨0, 2, (1, 0), a⟩, ⟨1, 3, (0, 1), a⟩]
```
<sub>`GaloisUtv/TruncSquare.lean`</sub>

```lean
theorem trunc_single :
    (truncNet a).specPoly =
      single (1, 1) (-a ^ 2) + single (1, -1) (-a ^ 2) + single (-1, 1) (-a ^ 2)
      + single (-1, -1) (-a ^ 2)
      + single (1, 0) (-(2 * a ^ 2 + 4 * a)) + single (-1, 0) (-(2 * a ^ 2 + 4 * a))
      + single (0, 1) (-(2 * a ^ 2 + 4 * a)) + single (0, -1) (-(2 * a ^ 2 + 4 * a))
      + single (0, 0) (12 * a ^ 2 + 16 * a)
```
<sub>`GaloisUtv/TruncSquare.lean`</sub>

```lean
theorem trunc_face (a : K) :
    faceAt (0, 1) 1 (truncNet a).specPoly =
      single (1, 1) (-a ^ 2) + single (-1, 1) (-a ^ 2) + single (0, 1) (-(2 * a ^ 2 + 4 * a))
```
<sub>`GaloisUtv/TruncSquare.lean`</sub>

```lean
theorem trunc_obstructed (F : Subfield ℝ) (a κ : ℝ) (ha0 : 0 < a) (hκ0 : 0 < κ)
    (hκ2 : κ ^ 2 = a + 1) (haF : a ∈ F) (hκF : κ ∉ F) :
    Obstructed F (truncNet a).specPoly
```
<sub>`GaloisUtv/TruncSquare.lean`</sub>

```lean
theorem trunc_obstructed_rat : Obstructed Qsub (truncNet (1 : ℝ)).specPoly
```
<sub>`GaloisUtv/TruncSquare.lean`</sub>

**Plain reading:** (`a` is a variable of the section, in any commutative ring `K`.) The cell of the proof of Proposition G.10 (a square `0123`, edges `0→2` in the cell to the right and
`1→3` in the cell above with conductance `a`). `det Δ` is the formula in the paper. The upper side (normal `(0,1)`) is
`Z·(−a²X − (2a² + 4a) − a²X⁻¹)`, side polynomial `a u² + (2a + 4)u + a`. It is obstructed for every `a > 0` in `F` with
`√(a+1) ∉ F`; for `a = 1`, `F = ℚ`: `u² + 6u + 1`.

### 5.2 3⁴.6, snub hexagonal (`GaloisUtv/SnubHex.lean`)

```lean
def snubHexEdges : List (Edge 6 K) :=
  [⟨0, 3, (0, 0), 1⟩, ⟨0, 1, (0, 1), 1⟩, ⟨0, 4, (-1, 0), 1⟩, ⟨0, 5, (-1, 0), 1⟩, ⟨0, 2, (0, 0), 1⟩,
   ⟨1, 2, (0, 0), 1⟩, ⟨1, 5, (-1, 0), 1⟩, ⟨1, 3, (-1, -1), 1⟩, ⟨1, 4, (-1, -1), 1⟩, ⟨2, 4, (0, 0), 1⟩,
   ⟨2, 3, (0, 0), 1⟩, ⟨2, 5, (-1, 0), 1⟩, ⟨3, 5, (0, 1), 1⟩, ⟨3, 4, (0, 0), 1⟩, ⟨4, 5, (0, 0), 1⟩]
```
<sub>`GaloisUtv/SnubHex.lean`</sub>

```lean
theorem snubHex_face :
    faceAt (1, 0) 2 (snubHexNet : Net ℝ).specPoly =
      single (2, 0) 1 + single (2, 1) (-14) + single (2, 2) 1
```
<sub>`GaloisUtv/SnubHex.lean`</sub>

```lean
theorem snubHex_obstructed (F : Subfield ℝ) (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ ^ 2 = 3) (hκF : κ ∉ F) :
    Obstructed F (snubHexNet : Net ℝ).specPoly
```
<sub>`GaloisUtv/SnubHex.lean`</sub>

**Plain reading:** the side with normal `(1,0)` is `X²(1 − 14Z + Z²)`, side polynomial `u² − 14u + 1` with root
`7 + 4√3`; obstructed for every `F` with `√3 ∉ F`, in particular `ℚ` (`snubHex_obstructed_rat`).

### 5.3 4.6.12, truncated trihexagonal (`GaloisUtv/TruncTrihex.lean`)

```lean
def tthEdges : List (Edge 12 K) :=
  [⟨1, 6, (0, 0), 1⟩, ⟨1, 9, (1, 0), 1⟩, ⟨1, 7, (0, 0), 1⟩, ⟨2, 6, (0, 0), 1⟩, ⟨3, 6, (-1, 0), 1⟩, ⟨2, 10, (0, 0), 1⟩, ⟨2, 11, (1, 0), 1⟩, ⟨0, 10, (0, 1), 1⟩, ⟨5, 10, (-1, 0), 1⟩, ⟨0, 7, (0, 0), 1⟩, ⟨0, 8, (0, 0), 1⟩, ⟨4, 7, (0, 0), 1⟩, ⟨4, 8, (0, 0), 1⟩, ⟨3, 8, (0, 0), 1⟩, ⟨4, 11, (0, 0), 1⟩, ⟨3, 9, (0, 0), 1⟩, ⟨5, 9, (0, -1), 1⟩, ⟨5, 11, (0, 0), 1⟩]
```
<sub>`GaloisUtv/TruncTrihex.lean`</sub>

The graph is bipartite; the vertices are renumbered so that every edge goes from `0–5` to `6–11` (the renumbering is
in the file header). `det Δ` is computed through the Schur complement: `Δ = [[3I, B], [C, 3I]]`, so
`det Δ = det(9I − CB)`. Each step is proved in Lean (`tth_laplacian`, `tth_blocks`, `tth_CB`, `tth_schur`, and Mathlib's
`det_fromBlocks₁₁`), and the 6×6 determinant is expanded (`tthT_det`):

```lean
theorem tth_specPoly_T : (tthNet : Net ℝ).specPoly = (tthT : Matrix (Fin 6) (Fin 6) (LP2 ℝ)).det
```
<sub>`GaloisUtv/TruncTrihex.lean`</sub>

```lean
theorem tth_face :
    faceAt (1, 0) 2 (tthNet : Net ℝ).specPoly =
      single (2, 0) 1 + single (2, 1) (-34) + single (2, 2) 1
```
<sub>`GaloisUtv/TruncTrihex.lean`</sub>

```lean
theorem tth_isTop : IsTop (1, 0) 2 (tthNet : Net ℝ).specPoly
```
<sub>`GaloisUtv/TruncTrihex.lean`</sub>

```lean
theorem tth_obstructed (F : Subfield ℝ) (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ ^ 2 = 2) (hκF : κ ∉ F) :
    Obstructed F (tthNet : Net ℝ).specPoly
```
<sub>`GaloisUtv/TruncTrihex.lean`</sub>

**Plain reading:** the side with normal `(1,0)` is `X²(1 − 34Z + Z²)`, side polynomial `u² − 34u + 1` with root
`17 + 12√2`; obstructed for every `F` with `√2 ∉ F`, in particular `ℚ` (`tth_obstructed_rat`).

### 5.4 `[3².6²; 3.6.3.6]`, the smallest obstructed example (`GaloisUtv/Small.lean`)

```lean
def smallEdges : List (Edge 3 K) :=
  [⟨0, 1, (0, 0), 1⟩, ⟨0, 1, (1, 0), 1⟩, ⟨0, 2, (1, 1), 1⟩, ⟨0, 2, (0, 1), 1⟩,
   ⟨1, 2, (0, 0), 1⟩, ⟨1, 2, (0, 1), 1⟩]
```
<sub>`GaloisUtv/Small.lean`</sub>

```lean
theorem smallNet_face :
    faceAt (0, 1) 1 (smallNet : Net ℝ).specPoly =
      single (1, 1) (-(1 : ℝ) ^ 2) + single (-1, 1) (-(1 : ℝ) ^ 2)
        + single (0, 1) (-(2 * (1 : ℝ) ^ 2 + 4 * 1))
```
<sub>`GaloisUtv/Small.lean`</sub>

```lean
theorem small_obstructed_rat : Obstructed Qsub (smallNet : Net ℝ).specPoly
```
<sub>`GaloisUtv/Small.lean`</sub>

**Plain reading:** 3 vertices, 6 edges. The upper side has the same side polynomial as 4.8² with `a = 1`,
`u² + 6u + 1`. (The paper also lists `u² + 10u + 1` for another side; that side is not used or proved here.)

## 6. Theorem G.9 for the concrete networks (`GaloisUtv/Graph.lean`, `GaloisUtv/TruncSquare.lean`)

```lean
theorem tth_sats1_rat (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (G : Net ℝ)
    (hreach : Relation.ReflTransGen (fun G G' => LocalMove Qsub G G' ∨ CoverStep G G')
      tthNet G) :
    ¬ IsMinimal G
```
<sub>`GaloisUtv/Graph.lean`</sub>

```lean
theorem tth_sats2 (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, PosR G → IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, PosR G → IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (hcomb : ∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMinimal G → IsMinimal H)
    (S : Set ℝ) (G₀ : Net ℝ) (hsk : G₀.skel = (tthNet : Net ℝ).skel)
    (G : Net ℝ) (hreach : Relation.ReflTransGen (fun G G' => PMove S G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G
```
<sub>`GaloisUtv/Graph.lean`</sub>

**Plain reading (Proposition G.10 for 4.6.12):** the network with unit conductances reaches no minimal network by
moves with rational parameters and cover steps (`tth_sats1_rat`), and no network with the same graph and **any** real
conductances reaches a minimal network by moves with any splitting parameters and cover steps (`tth_sats2`), given
Lemma G.5 (`H4`, `H4deg`) and `hcomb` for positive networks.

The same two statements are proved for the other networks with the same hypotheses: `trunc_sats1_rat`,
`trunc_sats2`, `trunc_sats2_geo` (with `Schrijver` + `Geo` instead of `H4`) for 4.8²; `snubHex_sats1_rat`,
`snubHex_sats2` for 3⁴.6; `small_sats2` for `[3².6²; 3.6.3.6]`; `snub_sats2` for the snub square. For 4.8² there is
also the conductance level for every weight `a`:

```lean
theorem trunc_sats1 (F : Subfield ℝ) (a κ : ℝ) (ha0 : 0 < a) (hκ0 : 0 < κ)
    (hκ2 : κ ^ 2 = a + 1) (haF : a ∈ F) (hκF : κ ∉ F) (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (G : Net ℝ)
    (hreach : Relation.ReflTransGen (fun G G' => LocalMove F G G' ∨ CoverStep G G') (truncNet a) G) :
    ¬ IsMinimal G
```
<sub>`GaloisUtv/TruncSquare.lean`</sub>

**[check]** In the `*_sats1_rat` theorems `H4`/`H4deg` are stated for all real conductances (as in
`lean-galois-snub`), in the `*_sats2` theorems only for positive ones. Without `hcomb` the stronger form is not
contradictory (read `IsMinimal` as "minimal graph and positive conductances").

## 7. Sanity checks (`GaloisUtv/Sanity.lean`)

These are not used by the main theorems. They check that the definitions mean what they should.

```lean
theorem tth_ev_one : evP 1 1 (tthNet : Net ℝ).specPoly = 0
```
<sub>`GaloisUtv/Sanity.lean`</sub>

**Plain reading:** `det Δ(1, 1) = 0` (the Laplacian with trivial character has row sums zero). Proved for every
network: `trunc_ev_one` (all `a`), `small_ev_one`, `snubHex_ev_one`, `tth_ev_one`, `snub_ev_one` (all `l`).

```lean
def sqNet : Net ℝ := ⟨1, [⟨0, 0, (1, 0), 1⟩, ⟨0, 0, (0, 1), 1⟩]⟩
```
<sub>`GaloisUtv/Sanity.lean`</sub>

```lean
def triNet : Net ℝ := ⟨1, [⟨0, 0, (1, 0), 1⟩, ⟨0, 0, (0, 1), 1⟩, ⟨0, 0, (1, 1), 1⟩]⟩
```
<sub>`GaloisUtv/Sanity.lean`</sub>

```lean
theorem sqNet_face : faceAt (1, 0) 1 sqNet.specPoly = single (1, 0) (-1)
```
<sub>`GaloisUtv/Sanity.lean`</sub>

```lean
theorem triNet_face : faceAt (1, 0) 1 triNet.specPoly = single (1, 0) (-1) + single (1, 1) (-1)
```
<sub>`GaloisUtv/Sanity.lean`</sub>

```lean
theorem triNet_face_root : evP 1 (-1) (faceAt (1, 0) 1 triNet.specPoly) = 0
```
<sub>`GaloisUtv/Sanity.lean`</sub>

**Plain reading:** for the minimal square and triangular lattices (one vertex per cell), the side with normal `(1,0)`
is a single monomial, respectively `−X(1 + Z)` with the rational root `Z = −1` (side polynomial `u + 1`, as in the
paper's table), as Lemma G.5 predicts. Only this one side is computed; that the minimal lattices are not
`Obstructed` (on every side) is **not** proved.

```lean
def deg {n : ℕ} {K : Type*} (E : List (Edge n K)) (i : Fin n) : ℕ :=
  (E.filter fun e => e.src = i).length + (E.filter fun e => e.tgt = i).length
```
<sub>`GaloisUtv/Sanity.lean`</sub>

```lean
theorem tth_shape : (tthEdges : List (Edge 12 ℤ)).length = 18 ∧ (∀ i, deg (tthEdges : List (Edge 12 ℤ)) i = 3) ∧
    ∀ e ∈ (tthEdges : List (Edge 12 ℤ)), e.src.val < 6 ∧ 6 ≤ e.tgt.val
```
<sub>`GaloisUtv/Sanity.lean`</sub>

**Plain reading:** 4.6.12 has 18 edges, every vertex has degree 3, and every edge joins `0–5` to `6–11`. Likewise
(`*_shape`): 4.8² has 6 edges and degree 3, `[3².6²; 3.6.3.6]` 6 edges and degree 4, 3⁴.6 15 edges and degree 5, the
snub square 10 edges and degree 5. These are checked by `decide`.

## 8. What is not formalised

1. **Lemma G.5** is a hypothesis (`H4`/`H4deg`, or `Schrijver` + `Geo`), as in `lean-galois-snub`.
2. **Minimality** is an abstract predicate. Theorem G.9(b) needs `hcomb` in addition. Train tracks are not formalised,
   and `Net` has no embedding in the torus, so "minimal" is read as a property of the periodic graph.
3. `Obstructed` asks for a real root (§1).
4. Separability in Lemma G.8 (that an irreducible factor of degree ≥ 2 has a second root) is not formalised.
5. 3⁴.6 and 4.6.12 are computed with unit conductances only (Theorem G.9(b) then covers all conductances on the same
   graph). The weighted side polynomials of the paper's table for these lattices are not formalised.
6. The `k`-uniform tilings (other than `[3².6²; 3.6.3.6]`), and the conjecture on the converse, are not formalised.
7. The edge lists are copied from the tiling data, not derived from a geometric construction; §7 checks their shape.
