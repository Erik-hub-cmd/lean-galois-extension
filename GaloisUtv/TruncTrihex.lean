import GaloisUtv.TruncSquare

/-!
# 4.6.12 (truncated trihexagonal): det Δ och Galois-hindret

Kanterna är tagna ur `snub_storre_torus/galois_utvidgning/kod/uniform12.json` (posten "4.6.12"),
alla med konduktans 1. Grafen är bipartit; noderna är omnumrerade så att den ena färgklassen är
`0–5` (gamla `0, 1, 4, 7, 8, 11`) och den andra `6–11` (gamla `2, 3, 5, 6, 9, 10`), och varje kant går
från den första klassen till den andra.

Determinanten räknas med Schur-komplementet: `Δ = [[3I, B], [C, 3I]]`, så
`det Δ = det(3I) · det(3I − C(3I)⁻¹B) = det T` med `T = 9I − CB` (6×6).
-/

noncomputable section
open LP2 AddMonoidAlgebra Matrix

variable {K : Type*} [CommRing K]

def tthEdges : List (Edge 12 K) :=
  [⟨1, 6, (0, 0), 1⟩, ⟨1, 9, (1, 0), 1⟩, ⟨1, 7, (0, 0), 1⟩, ⟨2, 6, (0, 0), 1⟩, ⟨3, 6, (-1, 0), 1⟩, ⟨2, 10, (0, 0), 1⟩, ⟨2, 11, (1, 0), 1⟩, ⟨0, 10, (0, 1), 1⟩, ⟨5, 10, (-1, 0), 1⟩, ⟨0, 7, (0, 0), 1⟩, ⟨0, 8, (0, 0), 1⟩, ⟨4, 7, (0, 0), 1⟩, ⟨4, 8, (0, 0), 1⟩, ⟨3, 8, (0, 0), 1⟩, ⟨4, 11, (0, 0), 1⟩, ⟨3, 9, (0, 0), 1⟩, ⟨5, 9, (0, -1), 1⟩, ⟨5, 11, (0, 0), 1⟩]

def tthNet : Net K := ⟨12, tthEdges⟩

section
local notation "X" => (mono (1, 0) : LP2 K)
local notation "Xi" => (mono (-1, 0) : LP2 K)
local notation "Z" => (mono (0, 1) : LP2 K)
local notation "Zi" => (mono (0, -1) : LP2 K)

def tthB : Matrix (Fin 6) (Fin 6) (LP2 K) :=
  !![0, -1, -1, 0, -Z, 0;
         -1, -1, 0, -X, 0, 0;
         -1, 0, 0, 0, -1, -X;
         -Xi, 0, -1, -1, 0, 0;
         0, -1, -1, 0, 0, -1;
         0, 0, 0, -Zi, -Xi, -1]

def tthC : Matrix (Fin 6) (Fin 6) (LP2 K) :=
  !![0, -1, -1, -X, 0, 0;
         -1, -1, 0, 0, -1, 0;
         -1, 0, 0, -1, -1, 0;
         0, -Xi, 0, -1, 0, -Z;
         -Zi, 0, -1, 0, 0, -X;
         0, 0, -Xi, 0, -1, -1]

def tthT : Matrix (Fin 6) (Fin 6) (LP2 K) :=
  !![-X*Xi + 7, -1, -X, -2*X, -1, -X;
         -1, 6, -2, -X, -Z, -1;
         -Xi, -2, 6, -1, -Z, -1;
         -2*Xi, -Xi, -1, -X*Xi - Z*Zi + 8, -Xi*Z, -Z;
         -1, -Zi, -Zi, -X*Zi, -X*Xi - Z*Zi + 8, -2*X;
         -Xi, -1, -1, -Zi, -2*Xi, -X*Xi + 7]

set_option maxHeartbeats 0 in
theorem tth_laplacian :
    (Matrix.of fun (i j : Fin 12) => ((tthNet : Net K).edges.map fun e => e.lap i j).sum) =
      !![3, 0, 0, 0, 0, 0, 0, -1, -1, 0, -Z, 0;
         0, 3, 0, 0, 0, 0, -1, -1, 0, -X, 0, 0;
         0, 0, 3, 0, 0, 0, -1, 0, 0, 0, -1, -X;
         0, 0, 0, 3, 0, 0, -Xi, 0, -1, -1, 0, 0;
         0, 0, 0, 0, 3, 0, 0, -1, -1, 0, 0, -1;
         0, 0, 0, 0, 0, 3, 0, 0, 0, -Zi, -Xi, -1;
         0, -1, -1, -X, 0, 0, 3, 0, 0, 0, 0, 0;
         -1, -1, 0, 0, -1, 0, 0, 3, 0, 0, 0, 0;
         -1, 0, 0, -1, -1, 0, 0, 0, 3, 0, 0, 0;
         0, -Xi, 0, -1, 0, -Z, 0, 0, 0, 3, 0, 0;
         -Zi, 0, -1, 0, 0, -X, 0, 0, 0, 0, 3, 0;
         0, 0, -Xi, 0, -1, -1, 0, 0, 0, 0, 0, 3] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.of_apply, tthNet, tthEdges, Edge.lap, mono_1_1, mono_m1_m1] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tthT_det :
    (tthT : Matrix (Fin 6) (Fin 6) (LP2 K)).det = (1) * (Xi*Xi*Zi*Zi) + (-34) * (Xi*Xi*Zi) + (1) * (Xi*Xi) + (-34) * (Xi*Zi*Zi) + (-2206) * (Xi*Zi) + (-2206) * (Xi) + (-34) * (Xi*Z) + (1) * (Zi*Zi) + (-2206) * (Zi) + (13434) * (1) + (-2206) * (Z) + (1) * (Z*Z) + (-34) * (X*Zi) + (-2206) * (X) + (-2206) * (X*Z) + (-34) * (X*Z*Z) + (1) * (X*X) + (-34) * (X*X*Z) + (1) * (X*X*Z*Z) := by
  simp [tthT, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination (45*X^3*Xi^3 + 45*X^2*Xi^2*Z*Zi - 1584*X^2*Xi^2 + 9*X^2*Xi*Z*Zi - 18*X^2*Xi*Z - 27*X^2*Xi + 9*X*Xi^2*Z*Zi - 18*X*Xi^2*Zi - 27*X*Xi^2 + 55*X*Xi*Z^2*Zi^2 - 1528*X*Xi*Z*Zi - 18*X*Xi*Z - 18*X*Xi*Zi + 17164*X*Xi + X*Z^2*Zi^2 - 25*X*Z^2*Zi - 70*X*Z*Zi + 587*X*Z + 631*X + Xi*Z^2*Zi^2 - 25*Xi*Z*Zi^2 - 70*Xi*Z*Zi + 587*Xi*Zi + 631*Xi - 761*Z^2*Zi^2 + 120*Z^2*Zi + 120*Z*Zi^2 + 12057*Z*Zi - 1572*Z - 1572*Zi - 57049) * mono_X_Xi (K := K) + (X^2*Z + X^2 - 16*X*Z*Zi + 239*X*Z + X*Zi - 182*X + Xi^2*Zi + Xi^2 - 16*Xi*Z*Zi + Xi*Z + 239*Xi*Zi - 182*Xi + 1760*Z*Zi + 239*Z + 239*Zi - 16214) * mono_Z_Zi (K := K)
end

section schur

local notation "D3" => (diagonal fun _ : Fin 6 => (3 : LP2 ℝ))

set_option maxHeartbeats 0 in
lemma tth_blocks :
    (Matrix.of fun (i j : Fin 12) => (((tthNet : Net ℝ).edges.map fun e => e.lap i j).sum : LP2 ℝ)).submatrix
        finSumFinEquiv finSumFinEquiv = fromBlocks D3 tthB tthC D3 := by
  rw [tth_laplacian]
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl

lemma c3_mul : (C (1 / 3 : ℝ) : LP2 ℝ) * 3 = 1 := by
  rw [← map_ofNat (C : ℝ →+* LP2 ℝ) 3, ← map_mul, ← map_one C]; congr 1; norm_num

instance invD3 : Invertible D3 where
  invOf := diagonal fun _ => C (1 / 3 : ℝ)
  invOf_mul_self := by rw [diagonal_mul_diagonal]; simp only [c3_mul]; exact diagonal_one
  mul_invOf_self := by rw [diagonal_mul_diagonal]; simp only [mul_comm (3 : LP2 ℝ), c3_mul]; exact diagonal_one

set_option maxHeartbeats 0 in
lemma tth_CB : (tthC * tthB : Matrix (Fin 6) (Fin 6) (LP2 ℝ)) = diagonal (fun _ => 9) - tthT := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, tthB, tthC, tthT, Matrix.sub_apply] <;> ring

lemma tth_schur : D3 - tthC * ⅟D3 * tthB = C (1 / 3 : ℝ) • (tthT : Matrix (Fin 6) (Fin 6) (LP2 ℝ)) := by
  have h3 := c3_mul
  show D3 - tthC * diagonal (fun _ => C (1 / 3 : ℝ)) * tthB = _
  have hd : (diagonal fun _ : Fin 6 => C (1 / 3 : ℝ)) = C (1 / 3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) (LP2 ℝ)) := by
    exact (smul_one_eq_diagonal _).symm
  rw [hd, Matrix.mul_smul, mul_one, Matrix.smul_mul, tth_CB]
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij; simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
    linear_combination (-3 : LP2 ℝ) * h3
  · simp [Matrix.sub_apply, Matrix.smul_apply, hij]

/-- **4.6.12:s spektralpolynom** = `det T` (Schur-komplement). -/
theorem tth_specPoly_T : (tthNet : Net ℝ).specPoly = (tthT : Matrix (Fin 6) (Fin 6) (LP2 ℝ)).det := by
  have h := (det_submatrix_equiv_self (finSumFinEquiv (m := 6) (n := 6))
    (Matrix.of fun (i j : Fin 12) => (((tthNet : Net ℝ).edges.map fun e => e.lap i j).sum : LP2 ℝ))).symm
  rw [tth_blocks, det_fromBlocks₁₁, tth_schur, det_smul,
    det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    ← mul_pow, mul_comm (3 : LP2 ℝ), c3_mul, one_pow, one_mul] at h
  exact h

end schur

theorem tth_single :
    (tthNet : Net ℝ).specPoly =
      single (-2, -2) (1) + single (-2, -1) (-34) + single (-2, 0) (1) + single (-1, -2) (-34) + single (-1, -1) (-2206) + single (-1, 0) (-2206) + single (-1, 1) (-34) + single (0, -2) (1) + single (0, -1) (-2206) + single (0, 0) (13434) + single (0, 1) (-2206) + single (0, 2) (1) + single (1, -1) (-34) + single (1, 0) (-2206) + single (1, 1) (-2206) + single (1, 2) (-34) + single (2, 0) (1) + single (2, 1) (-34) + single (2, 2) (1) := by
  rw [tth_specPoly_T, tthT_det]
  simp only [← mono_add]
  norm_num
  have h34 : (34 : LP2 ℝ) = C 34 := by rw [map_ofNat]
  have h2206 : (2206 : LP2 ℝ) = C 2206 := by rw [map_ofNat]
  have h13434 : (13434 : LP2 ℝ) = single 0 13434 := by rw [← C_apply, map_ofNat]
  rw [h34, h2206, h13434]
  simp only [C_mul_mono]
  simp only [mono]
  rfl

theorem tth_face :
    faceAt (1, 0) 2 (tthNet : Net ℝ).specPoly =
      single (2, 0) 1 + single (2, 1) (-34) + single (2, 2) 1 := by
  rw [tth_single]
  simp only [faceAt_add]
  rw [faceAt_single_pos _ _ (2, 0) _ (by simp [dot]), faceAt_single_pos _ _ (2, 1) _ (by simp [dot]),
    faceAt_single_pos _ _ (2, 2) _ (by simp [dot])]
  repeat rw [faceAt_single_neg _ _ _ _ (by simp [dot])]
  abel

theorem tth_isTop : IsTop (1, 0) 2 (tthNet : Net ℝ).specPoly := by
  intro v hv
  by_contra hlt
  push_neg at hlt
  have hne : ∀ w : ℤ × ℤ, dot (1, 0) w ≤ 2 → ∀ c : ℝ, (Finsupp.single w c) v = 0 := by
    intro w hw c
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    omega
  apply Finsupp.mem_support_iff.1 hv
  rw [tth_single]
  simp only [coeff_add, coeff_single, Finsupp.add_apply]
  simp [hne, dot]

namespace GaloisUtv

/-- **4.6.12 är hindrat** över varje `F` med `√2 ∉ F` (sidan `u² − 34u + 1`, roten `17 + 12√2`). -/
theorem tth_obstructed (F : Subfield ℝ) (κ : ℝ) (hκ0 : 0 < κ) (hκ2 : κ ^ 2 = 2) (hκF : κ ∉ F) :
    Obstructed F (tthNet : Net ℝ).specPoly := by
  have h17 : (17 : ℝ) ∈ F := by
    have := F.intCast_mem 17; simpa using this
  have h12 : (12 : ℝ) ∈ F := by
    have := F.intCast_mem 12; simpa using this
  have hD : κ ^ 2 ∈ F := by rw [hκ2]; have := F.intCast_mem 2; simpa using this
  have hu0 : (17 + 12 * κ : ℝ) ≠ 0 := by positivity
  have habs : |17 + 12 * κ| ≠ |17 - 12 * κ| := by
    intro h
    rcases abs_eq_abs.1 h with h | h
    · linarith
    · linarith
  refine obstructed_of_root F (n := (1, 0)) (by decide) (k := 2) tth_isTop ?_
    1 (Units.mk0 (17 + 12 * κ) hu0) ?_ (0, 1) ?_ ?_
  · intro h0
    have := congrArg (fun p : LP2 ℝ => p.coeff (2, 0)) h0
    simp only [tth_face] at this
    simp [coeff_add, coeff_single, Finsupp.single_apply] at this
  · rw [tth_face]
    simp only [map_add, evP_single, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Units.val_one, one_zpow, one_mul, zpow_one, zpow_zero, mul_one]
    norm_num
    linear_combination (144 : ℝ) * hκ2
  · intro s hs
    refine ⟨s.2, ?_⟩
    have : s.1 = 0 := by simpa [dot] using hs
    ext <;> simp [this]
  · intro j hj
    simp only [chi, zpow_one, zpow_zero, one_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      one_zpow]
    exact quad_zpow_not_mem F h17 h12 hD hκF habs hj

theorem tth_obstructed_rat : Obstructed Qsub (tthNet : Net ℝ).specPoly :=
  tth_obstructed Qsub (Real.sqrt 2) (Real.sqrt_pos.2 (by norm_num))
    (Real.sq_sqrt (by norm_num)) sqrt2_not_mem_Q

end GaloisUtv
