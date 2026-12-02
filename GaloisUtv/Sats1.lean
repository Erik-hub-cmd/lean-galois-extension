import LeanGalois.Lemma4
import LeanGalois.Smith
import GaloisUtv.LemmaB

/-!
# Sats 1: det allmänna Galois-kriteriet (konduktansnivå)

`GALOIS_UTVIDGNING.md`, Sats 1: har ett nät `G₀` med konduktanser i `F` ett sidpolynom med en
rot vars potenser alla ligger utanför `F` (invarianten `Obstructed F`), så når ingen ändlig följd av
drag och övertorusbyten ett minimalt nät. Sats 10.1 är specialfallet snub square.

Slutsteget "hindrat ⇒ inte minimalt" tas som hypotes `NotMin` och ges på två sätt:
* `notMin_of_H4`: ur Lemma 4 som abstrakt hypotes (`H4`, `H4deg`), som i `sats_10_1_cover`;
* `notMin_of_geo`: ur Schrijver-citatet och geometrin för geodetiska nät, som i `sats_10_1_geo`.
-/

noncomputable section

open LP2

namespace GaloisUtv

variable (F : Subfield ℝ)

/-- Alla konduktanser ligger i `F`. -/
def InF (G : Net ℝ) : Prop := ∀ e ∈ G.edges, e.cond ∈ F

/-- Slutsteget, ur Lemma 4 (`H4`, `H4deg`). -/
theorem notMin_of_H4 (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, IsMinimal G → ¬ TwoDirections G → G.edges = []) :
    ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G :=
  fun G hG hO => Obstructed.not_minimal IsMinimal TwoDirections H4 H4deg G hG hO

/-- Slutsteget, ur Schrijver-citatet (minimalt ⇒ geodetiskt med lokala drag) och geometrin. -/
theorem notMin_of_geo (IsMinimal IsGeodesic : Net ℝ → Prop)
    (Schrijver : ∀ G, IsMinimal G → ∃ G', Relation.ReflTransGen (LocalMove F) G G' ∧ IsGeodesic G')
    (Geo : ∀ G, IsGeodesic G → HasZigzags G) :
    ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G := by
  intro G hGF hO hmin
  obtain ⟨G', hpath, hgeo⟩ := Schrijver G hmin
  have key' : InF F G' ∧ Obstructed F G'.specPoly := by
    clear hgeo
    induction hpath with
    | refl => exact ⟨hGF, hO⟩
    | tail _ hm ih =>
      obtain ⟨hF', hO'⟩ := ih
      obtain ⟨c, hc, hP⟩ := hm.det_hyp
      exact ⟨hm.field_hyp F hF', hP ▸ hO'.C_mul hc⟩
  exact Obstructed.not_hasZigzags G' key'.1 key'.2 (Geo G' hgeo)

/-- Konduktanserna är positiva (reella). -/
def PosR (G : Net ℝ) : Prop := ∀ e ∈ G.edges, 0 < e.cond

/-- Slutsteget för **positiva** nät, ur Lemma 4 formulerad bara för positiva konduktanser
(som i texten). Används i Sats 2, där `IsMinimal` bara antas bero på grafen för positiva nät. -/
theorem notMin_of_H4_pos (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, PosR G → IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, PosR G → IsMinimal G → ¬ TwoDirections G → G.edges = []) :
    ∀ G : Net ℝ, InF F G → PosR G → Obstructed F G.specPoly → ¬ IsMinimal G := by
  intro G hGF hpos hO hmin
  exact notMin_of_H4 F (fun G => IsMinimal G ∧ PosR G) TwoDirections
    (fun G h ht => H4 G h.2 h.1 ht) (fun G h ht => H4deg G h.2 h.1 ht) G hGF hO ⟨hmin, hpos⟩

/-- Slutsteget för positiva nät ur Schrijver-citatet (för positiva minimala nät) och geometrin. -/
theorem notMin_of_geo_pos (IsMinimal IsGeodesic : Net ℝ → Prop)
    (Schrijver : ∀ G, PosR G → IsMinimal G →
      ∃ G', Relation.ReflTransGen (LocalMove F) G G' ∧ IsGeodesic G')
    (Geo : ∀ G, IsGeodesic G → HasZigzags G) :
    ∀ G : Net ℝ, InF F G → PosR G → Obstructed F G.specPoly → ¬ IsMinimal G := by
  intro G hGF hpos hO hmin
  exact notMin_of_geo F (fun G => IsMinimal G ∧ PosR G) IsGeodesic
    (fun G h => Schrijver G h.2 h.1) Geo G hGF hO ⟨hmin, hpos⟩

/-- Invarianten längs en följd av drag (godtycklig dragrelation `Move` som håller
konduktanserna i `F` och multiplicerar `det Δ` med en konstant `≠ 0`) och torusbyten. -/
theorem invariant_reach (Move : Net ℝ → Net ℝ → Prop)
    (hMoveF : ∀ G G', Move G G' → InF F G → InF F G')
    (hMoveDet : ∀ G G', Move G G' → ∃ c : ℝ, c ≠ 0 ∧ G'.specPoly = C c * G.specPoly)
    {G₀ G : Net ℝ} (hG₀F : InF F G₀) (hobs : Obstructed F G₀.specPoly)
    (hreach : Relation.ReflTransGen (fun G G' => Move G G' ∨ CoverStep G G') G₀ G) :
    InF F G ∧ Obstructed F G.specPoly := by
  induction hreach with
  | refl => exact ⟨hG₀F, hobs⟩
  | tail _ hmove ih =>
    obtain ⟨hF', hO⟩ := ih
    rcases hmove with hm | hm
    · obtain ⟨c, hc, hP⟩ := hMoveDet _ _ hm
      exact ⟨hMoveF _ _ hm hF', hP ▸ hO.C_mul hc⟩
    · exact ⟨hm.field_hyp F hF', hm.obstructed hO⟩

/-- **Sats 1, första påståendet** (allmän dragrelation). -/
theorem sats1_move (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (Move : Net ℝ → Net ℝ → Prop)
    (hMoveF : ∀ G G', Move G G' → InF F G → InF F G')
    (hMoveDet : ∀ G G', Move G G' → ∃ c : ℝ, c ≠ 0 ∧ G'.specPoly = C c * G.specPoly)
    (G₀ : Net ℝ) (hG₀F : InF F G₀) (hobs : Obstructed F G₀.specPoly)
    (G : Net ℝ) (hreach : Relation.ReflTransGen (fun G G' => Move G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G := by
  obtain ⟨h1, h2⟩ := invariant_reach F Move hMoveF hMoveDet hG₀F hobs hreach
  exact NotMin G h1 h2

/-- **Sats 1, första påståendet**, för hela draglistan i 10.1 (`LocalMove F`) och övertorusar. -/
theorem sats1 (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (G₀ : Net ℝ) (hG₀F : InF F G₀) (hobs : Obstructed F G₀.specPoly)
    (G : Net ℝ)
    (hreach : Relation.ReflTransGen (fun G G' => LocalMove F G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G :=
  sats1_move F IsMinimal NotMin (LocalMove F) (fun _ _ h => h.field_hyp F)
    (fun _ _ h => h.det_hyp) G₀ hG₀F hobs G hreach

/-- **Sats 1, andra ("starkare") påståendet**: låt `Gc` vara ett nät som nås från `G₀` med
torusbyten (t.ex. `G₀` på `T_Λ`). Inget nät `G'` med konduktanser i `F` och
`det Δ_{G'} = c · det Δ_{Gc}`, `c ≠ 0`, är minimalt. -/
theorem sats1_strong (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (G₀ : Net ℝ) (hobs : Obstructed F G₀.specPoly)
    (Gc : Net ℝ) (hcov : Relation.ReflTransGen CoverStep G₀ Gc)
    (G' : Net ℝ) (hG'F : InF F G') (c : ℝ) (hc : c ≠ 0) (hdet : G'.specPoly = C c * Gc.specPoly) :
    ¬ IsMinimal G' := by
  have hOc : Obstructed F Gc.specPoly := by
    clear hdet
    induction hcov with
    | refl => exact hobs
    | tail _ hm ih => exact hm.obstructed ih
  exact NotMin G' hG'F (hdet ▸ hOc.C_mul hc)

/-- **Sats 1 på varje övertorus `T_Λ`** (via Smiths normalform, som `sats_10_1_smith`). -/
theorem sats1_smith (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (G₀ : Net ℝ) (hG₀F : InF F G₀) (hobs : Obstructed F G₀.specPoly)
    (G : Net ℝ) (hG : Relation.ReflTransGen (fun G G' => LocalMove F G G' ∨ CoverStep G G') G₀ G)
    (Λ : Submodule ℤ (ℤ × ℤ)) (hΛ : Module.finrank ℤ Λ = 2) :
    ∃ φ : ℤ × ℤ ≃+ ℤ × ℤ, ∃ d₁ d₂ : ℕ, ∃ _ : NeZero d₁, ∃ _ : NeZero d₂,
      (∀ v, v ∈ Λ ↔ ∃ x y : ℤ, v = φ (d₁ * x, d₂ * y)) ∧ ¬ IsMinimal (G.coverSmith φ d₁ d₂) := by
  obtain ⟨φ, d₁, d₂, h1, h2, hv⟩ := lattice_smith Λ hΛ
  have : NeZero d₁ := ⟨h1⟩
  have : NeZero d₂ := ⟨h2⟩
  refine ⟨φ, d₁, d₂, inferInstance, inferInstance, hv, ?_⟩
  apply sats1 F IsMinimal NotMin G₀ hG₀F hobs
  exact hG.trans (Relation.ReflTransGen.mono (fun _ _ h => Or.inr h) _ _ (cover_reachable φ d₁ d₂ G))

end GaloisUtv
