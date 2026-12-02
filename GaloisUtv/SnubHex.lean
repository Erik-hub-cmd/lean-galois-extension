import GaloisUtv.TruncSquare

/-!
# 3⁴.6 (snub hexagonal): det Δ och Galois-hindret

Kanterna är tagna ur `snub_storre_torus/galois_utvidgning/kod/uniform12.json` (posten "3^4.6"),
alla med konduktans 1. `det Δ` har 19 monom; sidan med normal `(1,0)` är `X²(1 − 14Z + Z²)`.
-/

noncomputable section
open LP2 AddMonoidAlgebra
variable {K : Type*} [CommRing K]

/-- 3⁴.6 (snub hexagonal), alla konduktanser 1; kanter ur `uniform12.json`. -/
def snubHexEdges : List (Edge 6 K) :=
  [⟨0, 3, (0, 0), 1⟩, ⟨0, 1, (0, 1), 1⟩, ⟨0, 4, (-1, 0), 1⟩, ⟨0, 5, (-1, 0), 1⟩, ⟨0, 2, (0, 0), 1⟩,
   ⟨1, 2, (0, 0), 1⟩, ⟨1, 5, (-1, 0), 1⟩, ⟨1, 3, (-1, -1), 1⟩, ⟨1, 4, (-1, -1), 1⟩, ⟨2, 4, (0, 0), 1⟩,
   ⟨2, 3, (0, 0), 1⟩, ⟨2, 5, (-1, 0), 1⟩, ⟨3, 5, (0, 1), 1⟩, ⟨3, 4, (0, 0), 1⟩, ⟨4, 5, (0, 0), 1⟩]

def snubHexNet : Net K := ⟨6, snubHexEdges⟩

section
local notation "X" => (mono (1, 0) : LP2 K)
local notation "Xi" => (mono (-1, 0) : LP2 K)
local notation "Z" => (mono (0, 1) : LP2 K)
local notation "Zi" => (mono (0, -1) : LP2 K)

set_option maxHeartbeats 0 in
theorem snubHexNet_laplacian :
    (Matrix.of fun (i j : Fin 6) => ((snubHexNet : Net K).edges.map fun e => e.lap i j).sum) =
      !![5, -Z, -1, -1, -Xi, -Xi;
         -Zi, 5, -1, -Xi*Zi, -Xi*Zi, -Xi;
         -1, -1, 5, -1, -1, -Xi;
         -1, -X*Z, -1, 5, -1, -Z;
         -X, -X*Z, -1, -1, 5, -1;
         -X, -X, -X, -Zi, -1, 5] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.of_apply, snubHexNet, snubHexEdges, Edge.lap, mono_1_1, mono_m1_m1] <;> ring

set_option maxHeartbeats 0 in
theorem snubHexNet_specPoly_atoms :
    (Matrix.of fun (i j : Fin 6) => ((snubHexNet : Net K).edges.map fun e => e.lap i j).sum).det =
      (1) * (Xi*Xi*Zi*Zi) + (-14) * (Xi*Xi*Zi) + (1) * (Xi*Xi) + (-14) * (Xi*Zi*Zi) + (-826) * (Xi*Zi) + (-826) * (Xi) + (-14) * (Xi*Z) + (1) * (Zi*Zi) + (-826) * (Zi) + (5034) * (1) + (-826) * (Z) + (1) * (Z*Z) + (-14) * (X*Zi) + (-826) * (X) + (-826) * (X*Z) + (-14) * (X*Z*Z) + (1) * (X*X) + (-14) * (X*X*Z) + (1) * (X*X*Z*Z) := by
  rw [snubHexNet_laplacian]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination (-X^2*Xi^2*Z*Zi + X^2*Xi*Z*Zi + X^2*Xi*Z - X^2*Z + X*Xi^2*Z*Zi + X*Xi^2*Zi - 6*X*Xi*Z^2*Zi - 6*X*Xi*Z*Zi^2 + 203*X*Xi*Z*Zi - 43*X*Xi*Z - 43*X*Xi*Zi + 59*X*Xi + 7*X*Z^2*Zi - X*Z^2 - 43*X*Z*Zi - 100*X*Z - 17*X - Xi^2*Zi + 7*Xi*Z*Zi^2 - 43*Xi*Z*Zi - Xi*Zi^2 - 100*Xi*Zi - 17*Xi + 34*Z^2*Zi^2 - 70*Z^2*Zi - 70*Z*Zi^2 - 1888*Z*Zi - 478*Z - 478*Zi - 2979) * mono_X_Xi (K := K) + (-X^2*Z + X^2 + X*Z*Zi + 13*X*Z - X*Zi - 275*X - Xi^2*Zi + Xi^2 + Xi*Z*Zi - Xi*Z + 13*Xi*Zi - 275*Xi + 58*Z*Zi - 59*Z - 59*Zi - 2896) * mono_Z_Zi (K := K)
end

theorem snubHex_single :
    (snubHexNet : Net ℝ).specPoly =
      single (-2, -2) (1) + single (-2, -1) (-14) + single (-2, 0) (1) + single (-1, -2) (-14) + single (-1, -1) (-826) + single (-1, 0) (-826) + single (-1, 1) (-14) + single (0, -2) (1) + single (0, -1) (-826) + single (0, 0) (5034) + single (0, 1) (-826) + single (0, 2) (1) + single (1, -1) (-14) + single (1, 0) (-826) + single (1, 1) (-826) + single (1, 2) (-14) + single (2, 0) (1) + single (2, 1) (-14) + single (2, 2) (1) := by
  show (Matrix.of fun (i j : Fin 6) => ((snubHexNet : Net ℝ).edges.map fun e => e.lap i j).sum).det = _
  rw [snubHexNet_specPoly_atoms]
  simp only [← mono_add]
  norm_num
  have h14 : (14 : LP2 ℝ) = C 14 := by rw [map_ofNat]
  have h826 : (826 : LP2 ℝ) = C 826 := by rw [map_ofNat]
  have h5034 : (5034 : LP2 ℝ) = single 0 5034 := by rw [← C_apply, map_ofNat]
  rw [h14, h826, h5034]
  simp only [C_mul_mono]
  simp only [mono]
  rfl

theorem snubHex_face :
    faceAt (1, 0) 2 (snubHexNet : Net ℝ).specPoly =
      single (2, 0) 1 + single (2, 1) (-14) + single (2, 2) 1 := by
  rw [snubHex_single]
  simp only [faceAt_add]
  rw [faceAt_single_pos _ _ (2, 0) _ (by simp [dot]), faceAt_single_pos _ _ (2, 1) _ (by simp [dot]),
    faceAt_single_pos _ _ (2, 2) _ (by simp [dot])]
  repeat rw [faceAt_single_neg _ _ _ _ (by simp [dot])]
  abel

theorem snubHex_isTop : IsTop (1, 0) 2 (snubHexNet : Net ℝ).specPoly := by
  intro v hv
  by_contra hlt
  push_neg at hlt
  have hne : ∀ w : ℤ × ℤ, dot (1, 0) w ≤ 2 → ∀ c : ℝ, (Finsupp.single w c) v = 0 := by
    intro w hw c
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    omega
  apply Finsupp.mem_support_iff.1 hv
  rw [snubHex_single]
  simp only [coeff_add, coeff_single, Finsupp.add_apply]
  simp [hne, dot]

namespace GaloisUtv

/-- **3⁴.6 är hindrat** över varje `F` med `√3 ∉ F` (sidan `u² − 14u + 1`, roten `7 + 4√3`). -/
theorem snubHex_obstructed (F : Subfield ℝ) (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ ^ 2 = 3) (hκF : κ ∉ F) :
    Obstructed F (snubHexNet : Net ℝ).specPoly := by
  have h7 : (7 : ℝ) ∈ F := by
    have := F.intCast_mem 7; simpa using this
  have h4 : (4 : ℝ) ∈ F := by
    have := F.intCast_mem 4; simpa using this
  have hD : κ ^ 2 ∈ F := by rw [hκ2]; have := F.intCast_mem 3; simpa using this
  have hu0 : (7 + 4 * κ : ℝ) ≠ 0 := by positivity
  have habs : |7 + 4 * κ| ≠ |7 - 4 * κ| := by
    intro h
    rcases abs_eq_abs.1 h with h | h
    · linarith
    · linarith
  refine obstructed_of_root F (n := (1, 0)) (by decide) (k := 2) snubHex_isTop ?_
    1 (Units.mk0 (7 + 4 * κ) hu0) ?_ (0, 1) ?_ ?_
  · intro h0
    have := congrArg (fun p : LP2 ℝ => p.coeff (2, 0)) h0
    simp only [snubHex_face] at this
    simp [coeff_add, coeff_single, Finsupp.single_apply] at this
  · rw [snubHex_face]
    simp only [map_add, evP_single, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Units.val_one, one_zpow, one_mul, zpow_one, zpow_zero, mul_one]
    norm_num
    linear_combination (16 : ℝ) * hκ2
  · intro s hs
    refine ⟨s.2, ?_⟩
    have : s.1 = 0 := by simpa [dot] using hs
    ext <;> simp [this]
  · intro j hj
    simp only [chi, zpow_one, zpow_zero, one_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      one_zpow]
    exact quad_zpow_not_mem F h7 h4 hD hκF habs hj

theorem snubHex_obstructed_rat : Obstructed Qsub (snubHexNet : Net ℝ).specPoly :=
  snubHex_obstructed Qsub (Real.sqrt 3) (Real.sqrt_pos.2 (by norm_num))
    (Real.sq_sqrt (by norm_num)) sqrt3_not_mem_Q

end GaloisUtv
