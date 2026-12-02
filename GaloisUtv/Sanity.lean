import GaloisUtv.Graph

/-!
# Rimlighetssatser (sanity checks)

Kontroller av att definitionerna betyder det de ska. Inget här används i huvudsatserna.

1. **Laplacianen har radsumma 0:** för varje nät är `det Δ(1, 1) = 0` (`evP 1 1`).
2. **En sida hos de minimala gittren:** för kvadratgittret 4⁴ och triangelgittret 3⁶ (en nod per cell)
   är sidan med normal `(1,0)` ett monom respektive `−X(1 + Z)` med den rationella roten `Z = −1`
   (`u + 1`), som Lemma 4 förutsäger. Bara den sidan är räknad; `¬ Obstructed` är inte bevisat.
3. **Näten har rätt form:** antal kanter, grad i varje nod (3 för 4.8² och 4.6.12, 5 för 3⁴.6 och
   snub square, 4 för [3².6²; 3.6.3.6]) och bipartitheten hos 4.6.12, kontrollerade med `decide`.
-/

noncomputable section

open LP2 AddMonoidAlgebra

namespace GaloisUtv.Sanity

/-! ## 1. `det Δ(1, 1) = 0` -/

theorem trunc_ev_one (a : ℝ) : evP 1 1 (truncNet a).specPoly = 0 := by
  rw [trunc_single]; simp only [map_add, evP_single]; simp; ring

theorem small_ev_one : evP 1 1 (smallNet : Net ℝ).specPoly = 0 := by
  rw [smallNet_single]; simp only [map_add, evP_single]; norm_num

theorem snubHex_ev_one : evP 1 1 (snubHexNet : Net ℝ).specPoly = 0 := by
  rw [snubHex_single]; simp only [map_add, evP_single]; norm_num

theorem tth_ev_one : evP 1 1 (tthNet : Net ℝ).specPoly = 0 := by
  rw [tth_single]; simp only [map_add, evP_single]; norm_num

theorem snub_ev_one (l : ℝ) : evP 1 1 (snubNet l).specPoly = 0 := by
  rw [snub_single]; simp only [map_add, map_sub, evP_single]; simp; ring

/-! ## 2. Minimala gitter: sidan med normal `(1,0)` har en rationell rot -/

/-- Kvadratgittret 4⁴: en nod, kanter med förskjutning `(1,0)` och `(0,1)`. -/
def sqNet : Net ℝ := ⟨1, [⟨0, 0, (1, 0), 1⟩, ⟨0, 0, (0, 1), 1⟩]⟩

/-- Triangelgittret 3⁶: en nod, kanter med förskjutning `(1,0)`, `(0,1)` och `(1,1)`. -/
def triNet : Net ℝ := ⟨1, [⟨0, 0, (1, 0), 1⟩, ⟨0, 0, (0, 1), 1⟩, ⟨0, 0, (1, 1), 1⟩]⟩

theorem sqNet_specPoly :
    sqNet.specPoly = 4 - mono (1, 0) - mono (-1, 0) - mono (0, 1) - mono (0, -1) := by
  rw [sqNet, Net.specPoly_mk, Matrix.det_unique]
  simp [Edge.lap]; ring

theorem triNet_specPoly :
    triNet.specPoly = 6 - mono (1, 0) - mono (-1, 0) - mono (0, 1) - mono (0, -1)
      - mono (1, 1) - mono (-1, -1) := by
  rw [triNet, Net.specPoly_mk, Matrix.det_unique]
  simp [Edge.lap]; ring

lemma four_eq : (4 : LP2 ℝ) = single 0 4 := by rw [← C_apply, map_ofNat]
lemma six_eq : (6 : LP2 ℝ) = single 0 6 := by rw [← C_apply, map_ofNat]

/-- 4⁴: sidan med normal `(1,0)` är ett enda monom `−X` (sidpolynom av grad 0, inget hinder). -/
theorem sqNet_face : faceAt (1, 0) 1 sqNet.specPoly = single (1, 0) (-1) := by
  rw [sqNet_specPoly, four_eq]
  simp only [mono, faceAt_sub]
  rw [faceAt_single_pos _ _ (1, 0) _ (by simp [dot])]
  repeat rw [faceAt_single_neg _ _ _ _ (by simp [dot])]
  simp

/-- 3⁶: sidan med normal `(1,0)` är `−X(1 + Z)`, sidpolynomet `u + 1`. -/
theorem triNet_face : faceAt (1, 0) 1 triNet.specPoly = single (1, 0) (-1) + single (1, 1) (-1) := by
  rw [triNet_specPoly, six_eq]
  simp only [mono, faceAt_sub]
  rw [faceAt_single_pos _ _ (1, 0) _ (by simp [dot]), faceAt_single_pos _ _ (1, 1) _ (by simp [dot])]
  repeat rw [faceAt_single_neg _ _ _ _ (by simp [dot])]
  simp; abel

/-- Sidans enda rot är rationell: `Z = −1` (med `X = 1`). -/
theorem triNet_face_root : evP 1 (-1) (faceAt (1, 0) 1 triNet.specPoly) = 0 := by
  rw [triNet_face]; simp

/-! ## 3. Nätens form -/

/-- Grad av nod `i` (en ögla räknas två gånger). -/
def deg {n : ℕ} {K : Type*} (E : List (Edge n K)) (i : Fin n) : ℕ :=
  (E.filter fun e => e.src = i).length + (E.filter fun e => e.tgt = i).length

theorem trunc_shape : (truncEdges (1 : ℤ)).length = 6 ∧ ∀ i, deg (truncEdges (1 : ℤ)) i = 3 := by decide
theorem small_shape : (smallEdges : List (Edge 3 ℤ)).length = 6 ∧ ∀ i, deg (smallEdges : List (Edge 3 ℤ)) i = 4 := by decide
theorem snubHex_shape : (snubHexEdges : List (Edge 6 ℤ)).length = 15 ∧ ∀ i, deg (snubHexEdges : List (Edge 6 ℤ)) i = 5 := by decide
theorem snub_shape : (snubEdges (1 : ℤ)).length = 10 ∧ ∀ i, deg (snubEdges (1 : ℤ)) i = 5 := by decide
theorem tth_shape : (tthEdges : List (Edge 12 ℤ)).length = 18 ∧ (∀ i, deg (tthEdges : List (Edge 12 ℤ)) i = 3) ∧
    ∀ e ∈ (tthEdges : List (Edge 12 ℤ)), e.src.val < 6 ∧ 6 ≤ e.tgt.val := by decide

end GaloisUtv.Sanity
