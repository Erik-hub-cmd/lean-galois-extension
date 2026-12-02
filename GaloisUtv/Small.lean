import GaloisUtv.TruncSquare

/-!
# Det minsta hindrade nätet i datan: 2-uniforma [3².6²; 3.6.3.6]

`GALOIS_UTVIDGNING.md` 0 och 4: 3 noder och 6 kanter per cell. Kanterna är tagna ur
`galois_utvidgning/kod/uniform12.json` (posten "3^2.6^2 ; 3.6.3.6"), alla med konduktans `1`:
`0–1` (förskjutning `(0,0)` och `(1,0)`), `0–2` (`(1,1)` och `(0,1)`), `1–2` (`(0,0)` och `(0,1)`).

* `smallNet_specPoly`: `det Δ = −(X + X⁻¹)(Z + Z⁻¹) − 10(X + X⁻¹) − 6(Z + Z⁻¹) + 36`.
* Övre sidan har samma sidpolynom som 4.8² med `a = 1`, alltså `u² + 6u + 1`
  (den högra sidan ger `u² + 10u + 1`, används inte här), och nätet är hindrat över `ℚ`.
-/

noncomputable section

open LP2 AddMonoidAlgebra

variable {K : Type*} [CommRing K]

def smallEdges : List (Edge 3 K) :=
  [⟨0, 1, (0, 0), 1⟩, ⟨0, 1, (1, 0), 1⟩, ⟨0, 2, (1, 1), 1⟩, ⟨0, 2, (0, 1), 1⟩,
   ⟨1, 2, (0, 0), 1⟩, ⟨1, 2, (0, 1), 1⟩]

def smallNet : Net K := ⟨3, smallEdges⟩

section small
local notation "X" => (mono (1, 0) : LP2 K)
local notation "Xi" => (mono (-1, 0) : LP2 K)
local notation "Z" => (mono (0, 1) : LP2 K)
local notation "Zi" => (mono (0, -1) : LP2 K)

theorem smallNet_laplacian :
    (Matrix.of fun (i j : Fin 3) => ((smallNet : Net K).edges.map fun e => e.lap i j).sum) =
      !![4, -X - 1, -X*Z - Z;
         -Xi - 1, 4, -Z - 1;
         -Xi*Zi - Zi, -Zi - 1, 4] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.of_apply, smallNet, smallEdges, Edge.lap, mono_1_1, mono_m1_m1] <;> ring

theorem smallNet_specPoly :
    (smallNet : Net K).specPoly =
      C (-1) * (mono (1, 1) + mono (1, -1) + mono (-1, 1) + mono (-1, -1))
      + C (-10) * (mono (1, 0) + mono (-1, 0)) + C (-6) * (mono (0, 1) + mono (0, -1)) + C 36 := by
  show (Matrix.of fun (i j : Fin 3) => ((smallNet : Net K).edges.map fun e => e.lap i j).sum).det = _
  rw [smallNet_laplacian]
  simp [Matrix.det_fin_three]
  rw [mono_1_1, mono_1_m1, mono_m1_1, mono_m1_m1]
  simp only [map_neg, map_one, map_ofNat]
  linear_combination
    (-6*Z*Zi - Z - Zi - 4) * mono_X_Xi (K := K) + (-6*X - 6*Xi - 16) * mono_Z_Zi (K := K)

end small

theorem smallNet_single :
    (smallNet : Net ℝ).specPoly =
      single (1, 1) (-1) + single (1, -1) (-1) + single (-1, 1) (-1) + single (-1, -1) (-1)
      + single (1, 0) (-10) + single (-1, 0) (-10) + single (0, 1) (-6) + single (0, -1) (-6)
      + single (0, 0) 36 := by
  rw [smallNet_specPoly]
  simp only [mul_add, C_mul_mono]
  rw [C_apply]
  abel

theorem smallNet_face :
    faceAt (0, 1) 1 (smallNet : Net ℝ).specPoly =
      single (1, 1) (-(1 : ℝ) ^ 2) + single (-1, 1) (-(1 : ℝ) ^ 2)
        + single (0, 1) (-(2 * (1 : ℝ) ^ 2 + 4 * 1)) := by
  rw [smallNet_single]
  simp only [faceAt_add]
  rw [faceAt_single_pos _ _ (1, 1) _ (by simp [dot]), faceAt_single_pos _ _ (-1, 1) _ (by simp [dot]),
    faceAt_single_pos _ _ (0, 1) _ (by simp [dot])]
  repeat rw [faceAt_single_neg _ _ _ _ (by simp [dot])]
  norm_num

theorem smallNet_isTop : IsTop (0, 1) 1 (smallNet : Net ℝ).specPoly := by
  intro v hv
  by_contra hlt
  push_neg at hlt
  have hne : ∀ w : ℤ × ℤ, dot (0, 1) w ≤ 1 → ∀ c : ℝ, (Finsupp.single w c) v = 0 := by
    intro w hw c
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    omega
  apply Finsupp.mem_support_iff.1 hv
  rw [smallNet_single]
  simp only [coeff_add, coeff_single, Finsupp.add_apply]
  simp [hne, dot]

namespace GaloisUtv

/-- **[3².6²; 3.6.3.6] är hindrat över `ℚ`** (övre sidan `u² + 6u + 1`). -/
theorem small_obstructed_rat : Obstructed Qsub (smallNet : Net ℝ).specPoly := by
  refine obstructed_of_face Qsub 1 (Real.sqrt 2) one_pos (Real.sqrt_pos.2 (by norm_num)) ?_
    (Subfield.one_mem _) sqrt2_not_mem_Q _ smallNet_isTop smallNet_face
  rw [Real.sq_sqrt (by norm_num)]; norm_num

end GaloisUtv
