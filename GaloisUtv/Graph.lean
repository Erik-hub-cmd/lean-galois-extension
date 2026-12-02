import GaloisUtv.Sats2
import GaloisUtv.TruncSquare
import GaloisUtv.Small
import GaloisUtv.SnubHex
import GaloisUtv.TruncTrihex

/-!
# Sats 2 för 4.8² och snub square: grafhinder för alla konduktanser

Ett nät `G₀` med samma skelett som 4.8² (resp. snub square) och **godtyckliga** reella
konduktanser på de sex (resp. tio) kanterna når aldrig ett minimalt nät, med några delningsval,
på någon övertorus. Hypoteserna är Lemma 4 för positiva nät (`H4`, `H4deg`) och att minimalitet
bara beror på skelettet för positiva nät (`hcomb`).
-/

noncomputable section

open LP2 AddMonoidAlgebra

namespace GaloisUtv

theorem trunc_pos : Pos Qsub (truncNet (1 : ℝ)) := by
  show ∀ e ∈ truncEdges (1 : ℝ), 0 < e.cond ∧ e.cond ∈ Qsub
  intro e he
  simp only [truncEdges, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨one_pos, Subfield.one_mem _⟩

theorem snub_pos : Pos Qsub (snubNet (1 : ℝ)) := by
  show ∀ e ∈ snubEdges (1 : ℝ), 0 < e.cond ∧ e.cond ∈ Qsub
  intro e he
  simp only [snubEdges, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨one_pos, Subfield.one_mem _⟩

theorem snub_obstructed_rat : Obstructed Qsub (snubNet (1 : ℝ)).specPoly := by
  refine snub_obstructed Qsub 1 (Real.sqrt 3) one_pos (Real.sqrt_pos.2 (by norm_num)) ?_
    (Subfield.one_mem _) sqrt3_not_mem_Q
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- **4.8², grafnivå (Sats 2).** -/
theorem trunc_sats2 (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, PosR G → IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, PosR G → IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (hcomb : ∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMinimal G → IsMinimal H)
    (S : Set ℝ) (G₀ : Net ℝ) (hsk : G₀.skel = (truncNet (1 : ℝ)).skel)
    (G : Net ℝ) (hreach : Relation.ReflTransGen (fun G G' => PMove S G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G :=
  sats2 Qsub IsMinimal (notMin_of_H4_pos Qsub IsMinimal TwoDirections H4 H4deg) hcomb
    (truncNet 1) trunc_pos trunc_obstructed_rat S G₀ hsk G hreach

/-- **Snub square, grafnivå (Sats 2).** Första meningen i Sats 10.1: alla konduktanser. -/
theorem snub_sats2 (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, PosR G → IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, PosR G → IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (hcomb : ∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMinimal G → IsMinimal H)
    (S : Set ℝ) (G₀ : Net ℝ) (hsk : G₀.skel = (snubNet (1 : ℝ)).skel)
    (G : Net ℝ) (hreach : Relation.ReflTransGen (fun G G' => PMove S G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G :=
  sats2 Qsub IsMinimal (notMin_of_H4_pos Qsub IsMinimal TwoDirections H4 H4deg) hcomb
    (snubNet 1) snub_pos snub_obstructed_rat S G₀ hsk G hreach

/-- Samma sak med Schrijver-citatet och geometrin som hypoteser. -/
theorem trunc_sats2_geo (IsMinimal IsGeodesic : Net ℝ → Prop)
    (Schrijver : ∀ G, PosR G → IsMinimal G →
      ∃ G', Relation.ReflTransGen (LocalMove Qsub) G G' ∧ IsGeodesic G')
    (Geo : ∀ G, IsGeodesic G → HasZigzags G)
    (hcomb : ∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMinimal G → IsMinimal H)
    (S : Set ℝ) (G₀ : Net ℝ) (hsk : G₀.skel = (truncNet (1 : ℝ)).skel)
    (G : Net ℝ) (hreach : Relation.ReflTransGen (fun G G' => PMove S G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G :=
  sats2 Qsub IsMinimal (notMin_of_geo_pos Qsub IsMinimal IsGeodesic Schrijver Geo) hcomb
    (truncNet 1) trunc_pos trunc_obstructed_rat S G₀ hsk G hreach

theorem small_pos : Pos Qsub (smallNet : Net ℝ) := by
  show ∀ e ∈ (smallEdges : List (Edge 3 ℝ)), 0 < e.cond ∧ e.cond ∈ Qsub
  intro e he
  simp only [smallEdges, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨one_pos, Subfield.one_mem _⟩

/-- **[3².6²; 3.6.3.6], grafnivå (Sats 2)**: det minsta hindrade nätet i datan. -/
theorem small_sats2 (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, PosR G → IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, PosR G → IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (hcomb : ∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMinimal G → IsMinimal H)
    (S : Set ℝ) (G₀ : Net ℝ) (hsk : G₀.skel = (smallNet : Net ℝ).skel)
    (G : Net ℝ) (hreach : Relation.ReflTransGen (fun G G' => PMove S G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G :=
  sats2 Qsub IsMinimal (notMin_of_H4_pos Qsub IsMinimal TwoDirections H4 H4deg) hcomb
    smallNet small_pos small_obstructed_rat S G₀ hsk G hreach

theorem snubHex_pos : Pos Qsub (snubHexNet : Net ℝ) := by
  show ∀ e ∈ (snubHexEdges : List (Edge 6 ℝ)), 0 < e.cond ∧ e.cond ∈ Qsub
  intro e he
  simp only [snubHexEdges, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨one_pos, Subfield.one_mem _⟩

/-- **3⁴.6, konduktansnivå (Sats 1)**, alla konduktanser 1, rationella delningsval. -/
theorem snubHex_sats1_rat (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (G : Net ℝ)
    (hreach : Relation.ReflTransGen (fun G G' => LocalMove Qsub G G' ∨ CoverStep G G')
      snubHexNet G) :
    ¬ IsMinimal G :=
  sats1 Qsub IsMinimal (notMin_of_H4 Qsub IsMinimal TwoDirections H4 H4deg) _
    (fun e he => (snubHex_pos e he).2) snubHex_obstructed_rat G hreach

/-- **3⁴.6, grafnivå (Sats 2)**: alla reella konduktanser på de 15 kanterna. -/
theorem snubHex_sats2 (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, PosR G → IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, PosR G → IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (hcomb : ∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMinimal G → IsMinimal H)
    (S : Set ℝ) (G₀ : Net ℝ) (hsk : G₀.skel = (snubHexNet : Net ℝ).skel)
    (G : Net ℝ) (hreach : Relation.ReflTransGen (fun G G' => PMove S G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G :=
  sats2 Qsub IsMinimal (notMin_of_H4_pos Qsub IsMinimal TwoDirections H4 H4deg) hcomb
    snubHexNet snubHex_pos snubHex_obstructed_rat S G₀ hsk G hreach

theorem tth_pos : Pos Qsub (tthNet : Net ℝ) := by
  show ∀ e ∈ (tthEdges : List (Edge 12 ℝ)), 0 < e.cond ∧ e.cond ∈ Qsub
  intro e he
  simp only [tthEdges, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨one_pos, Subfield.one_mem _⟩

/-- **4.6.12, konduktansnivå (Sats 1)**, alla konduktanser 1, rationella delningsval. -/
theorem tth_sats1_rat (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (G : Net ℝ)
    (hreach : Relation.ReflTransGen (fun G G' => LocalMove Qsub G G' ∨ CoverStep G G')
      tthNet G) :
    ¬ IsMinimal G :=
  sats1 Qsub IsMinimal (notMin_of_H4 Qsub IsMinimal TwoDirections H4 H4deg) _
    (fun e he => (tth_pos e he).2) tth_obstructed_rat G hreach

/-- **4.6.12, grafnivå (Sats 2)**: alla reella konduktanser på de 18 kanterna. -/
theorem tth_sats2 (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, PosR G → IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, PosR G → IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (hcomb : ∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMinimal G → IsMinimal H)
    (S : Set ℝ) (G₀ : Net ℝ) (hsk : G₀.skel = (tthNet : Net ℝ).skel)
    (G : Net ℝ) (hreach : Relation.ReflTransGen (fun G G' => PMove S G G' ∨ CoverStep G G') G₀ G) :
    ¬ IsMinimal G :=
  sats2 Qsub IsMinimal (notMin_of_H4_pos Qsub IsMinimal TwoDirections H4 H4deg) hcomb
    tthNet tth_pos tth_obstructed_rat S G₀ hsk G hreach

/-! ## Rimlighetskontroller -/

/-- 4.8² med konduktanser `(1, a)` har samma skelett som med `(1, 1)`, så Sats 2 täcker alla `a`. -/
example (a : ℝ) : (truncNet a).skel = (truncNet (1 : ℝ)).skel := rfl

/-- Sidpolynomet för `a = 1`: `−(X + 6 + X⁻¹)·Z`, alltså `u² + 6u + 1`. -/
example : faceAt (0, 1) 1 (truncNet (1 : ℝ)).specPoly =
    single (1, 1) (-1) + single (-1, 1) (-1) + single (0, 1) (-6) := by
  rw [trunc_face]; norm_num


/-! ## Kontroll: varför positiviteten behövs i Sats 2 -/

/-
Från granskningen (`GRANSKNING.md` 3.1, `granskning_kod/Kontroll.lean`). `kNet d` är snub squares tio
kanter (konduktans 1) plus två kanter `0→3` med förskjutning `(0,−1)` och `1→2` med `(1,0)`, båda med
konduktans `d`. Som periodisk graf är `kNet 1` triangelgittret 3⁶ på en torus med 4 noder (granskningens
`tri.py`), alltså minimalt. `kNet 0` har samma graf och samma `det Δ` som snub square, alltså hindrat.

`gammal_formulering_motsagelse`: med den **första** formuleringen av hypoteserna (Lemma 4 och
`hcomb` för alla reella konduktanser) följer att `kNet 1` inte är minimalt. Därför är hypoteserna i
`sats2` nu begränsade till positiva nät, och då kan `kNet 1` mycket väl vara minimalt: `kNet 0` är inte
positivt, så `hcomb` säger ingenting om det.
-/

def kEdges (d : ℝ) : List (Edge 4 ℝ) :=
  snubEdges (1 : ℝ) ++ [⟨0, 3, (0, -1), d⟩, ⟨1, 2, (1, 0), d⟩]

def kNet (d : ℝ) : Net ℝ := ⟨4, kEdges d⟩

lemma kNet_skel (d d' : ℝ) : (kNet d).skel = (kNet d').skel := rfl

lemma kNet0_specPoly : (kNet 0).specPoly = (snubNet (1 : ℝ)).specPoly := by
  show (Net.mk 4 (kEdges 0)).specPoly = (Net.mk 4 (snubEdges (1 : ℝ))).specPoly
  refine laplacian_eq_of_lap fun i j => ?_
  rw [kEdges, List.map_append, List.sum_append]
  have h0 : (([⟨0, 3, (0, -1), 0⟩, ⟨1, 2, (1, 0), 0⟩] : List (Edge 4 ℝ)).map
      fun e => e.lap i j).sum = 0 := by
    simp [Edge.lap]
  rw [h0, add_zero]

lemma kNet0_inF : InF Qsub (kNet 0) := by
  show ∀ e ∈ kEdges 0, e.cond ∈ Qsub
  intro e he
  simp only [kEdges, snubEdges, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Subfield.one_mem _ | exact Subfield.zero_mem _

/-- Den **gamla** (felaktiga) formuleringen av hypoteserna säger att 3⁶ (`kNet 1`) inte är minimalt. -/
theorem gammal_formulering_motsagelse (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (hcomb : ∀ G H : Net ℝ, G.skel = H.skel → IsMinimal G → IsMinimal H) :
    ¬ IsMinimal (kNet 1) := by
  intro h
  have h0 : IsMinimal (kNet 0) := hcomb _ _ (kNet_skel 1 0) h
  have hO : Obstructed Qsub (kNet 0).specPoly := by
    rw [kNet0_specPoly]; exact snub_obstructed_rat
  exact notMin_of_H4 Qsub IsMinimal TwoDirections H4 H4deg _ kNet0_inF hO h0

/-- Med de **nya** hypoteserna går det inte att dra den slutsatsen: modellen
"samma graf som `kNet 1` och positiva konduktanser" uppfyller `hcomb` och gör `kNet 1` minimalt. -/
theorem ny_formulering_kNet :
    let IsMin : Net ℝ → Prop := fun G => G.skel = (kNet 1).skel ∧ PosR G
    (∀ G H : Net ℝ, PosR H → G.skel = H.skel → IsMin G → IsMin H) ∧ IsMin (kNet 1) := by
  refine ⟨fun G H hH hsk hG => ⟨hsk ▸ hG.1, hH⟩, rfl, ?_⟩
  show ∀ e ∈ kEdges 1, 0 < e.cond
  intro e he
  simp only [kEdges, snubEdges, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact one_pos

end GaloisUtv
