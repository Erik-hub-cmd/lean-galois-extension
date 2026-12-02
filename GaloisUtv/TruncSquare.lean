import LeanGalois.Examples
import LeanGalois.Galois
import LeanGalois.Concrete
import GaloisUtv.Sats1

/-!
# 4.8² (truncated square): det Δ, sidpolynom och Galois-hindret

`GALOIS_UTVIDGNING.md` 3.2. Cell: en kvadrat med noderna 0, 1, 2, 3 (kanter 0–1–2–3–0 med
konduktans 1) och två förbindelsekanter med konduktans `a`: nod 0 till nod 2 i cellen till höger
(`X`) och nod 1 till nod 3 i cellen ovanför (`Z`).

* `truncNet_specPoly`: `det Δ = −a²(X + X⁻¹)(Z + Z⁻¹) − (2a² + 4a)(X + X⁻¹ + Z + Z⁻¹) + 12a² + 16a`.
* `trunc_face`: övre sidan (normal `(0,1)`, nivå 1) är `Z · (−a² X − (2a² + 4a) − a² X⁻¹)`,
  alltså sidpolynomet `a u² + (2a + 4) u + a` i `u = X` (sånär som på faktorn `−a`).
* `trunc_obstructed`: för `a ∈ F`, `a > 0`, `√(a+1) ∉ F` är `det Δ` hindrat (roten
  `u = (−(a+2) + 2√(a+1))/a`, konjugatet har annat belopp).
* `trunc_obstructed_rat`: `F = ℚ`, `a = 1` (`u² + 6u + 1`, `√2 ∉ ℚ`).
-/

noncomputable section

open LP2 AddMonoidAlgebra

variable {K : Type*} [CommRing K]

def truncEdges (a : K) : List (Edge 4 K) :=
  [⟨0, 1, (0, 0), 1⟩, ⟨1, 2, (0, 0), 1⟩, ⟨2, 3, (0, 0), 1⟩, ⟨3, 0, (0, 0), 1⟩,
   ⟨0, 2, (1, 0), a⟩, ⟨1, 3, (0, 1), a⟩]

/-- 4.8² med konduktans 1 på kvadratkanterna (4|8) och `a` på förbindelsekanterna (8|8). -/
def truncNet (a : K) : Net K := ⟨4, truncEdges a⟩

section trunc
variable (a : K)
local notation "X" => (mono (1, 0) : LP2 K)
local notation "Xi" => (mono (-1, 0) : LP2 K)
local notation "Z" => (mono (0, 1) : LP2 K)
local notation "Zi" => (mono (0, -1) : LP2 K)
local notation "L" => (C a : LP2 K)

theorem truncNet_laplacian :
    (Matrix.of fun (i j : Fin 4) => ((truncNet a).edges.map fun e => e.lap i j).sum) =
      !![L + 2, -1, -L*X, -1;
         -1, L + 2, -1, -L*Z;
         -L*Xi, -1, L + 2, -1;
         -1, -L*Zi, -1, L + 2] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, truncNet, truncEdges, Edge.lap] <;> ring

set_option maxHeartbeats 2000000 in
/-- **4.8²:s spektralpolynom** (avsnitt 3.2):
`−a²(X + X⁻¹)(Z + Z⁻¹) − (2a² + 4a)(X + X⁻¹ + Z + Z⁻¹) + 12a² + 16a`. -/
theorem truncNet_specPoly :
    (truncNet a).specPoly =
      C (-a ^ 2) * (mono (1, 1) + mono (1, -1) + mono (-1, 1) + mono (-1, -1))
      + C (-(2 * a ^ 2 + 4 * a)) * (mono (1, 0) + mono (-1, 0) + mono (0, 1) + mono (0, -1))
      + C (12 * a ^ 2 + 16 * a) := by
  show (Matrix.of fun (i j : Fin 4) => ((truncNet a).edges.map fun e => e.lap i j).sum).det = _
  rw [truncNet_laplacian]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  rw [mono_1_1, mono_1_m1, mono_m1_1, mono_m1_m1]
  simp only [map_mul, map_add, map_neg, map_pow, map_ofNat]
  linear_combination
    (L^4*Z*Zi - L^4 - 4*L^3 - 4*L^2) * mono_X_Xi (K := K)
    + (-4*L^3 - 4*L^2) * mono_Z_Zi (K := K)

/-- Som summa av termer `single v c`. -/
theorem trunc_single :
    (truncNet a).specPoly =
      single (1, 1) (-a ^ 2) + single (1, -1) (-a ^ 2) + single (-1, 1) (-a ^ 2)
      + single (-1, -1) (-a ^ 2)
      + single (1, 0) (-(2 * a ^ 2 + 4 * a)) + single (-1, 0) (-(2 * a ^ 2 + 4 * a))
      + single (0, 1) (-(2 * a ^ 2 + 4 * a)) + single (0, -1) (-(2 * a ^ 2 + 4 * a))
      + single (0, 0) (12 * a ^ 2 + 16 * a) := by
  rw [truncNet_specPoly]
  simp only [mul_add, C_mul_mono]
  rw [C_apply]
  abel

end trunc

/-- Övre sidan (normal `(0,1)`, nivå 1). -/
theorem trunc_face (a : K) :
    faceAt (0, 1) 1 (truncNet a).specPoly =
      single (1, 1) (-a ^ 2) + single (-1, 1) (-a ^ 2) + single (0, 1) (-(2 * a ^ 2 + 4 * a)) := by
  rw [trunc_single]
  simp only [faceAt_add]
  rw [faceAt_single_pos _ _ (1, 1) _ (by simp [dot]), faceAt_single_pos _ _ (-1, 1) _ (by simp [dot]),
    faceAt_single_pos _ _ (0, 1) _ (by simp [dot])]
  repeat rw [faceAt_single_neg _ _ _ _ (by simp [dot])]
  abel

theorem trunc_isTop (a : K) : IsTop (0, 1) 1 (truncNet a).specPoly := by
  intro v hv
  by_contra hlt
  push_neg at hlt
  have hne : ∀ w : ℤ × ℤ, dot (0, 1) w ≤ 1 → ∀ c : K, (Finsupp.single w c) v = 0 := by
    intro w hw c
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    omega
  apply Finsupp.mem_support_iff.1 hv
  rw [trunc_single]
  simp only [coeff_add, coeff_single, Finsupp.add_apply]
  simp [hne, dot]

namespace GaloisUtv

/-- Hindret ur sidpolynomet `−a²X − (2a²+4a) − a²X⁻¹` (gånger `Z`) på övre sidan. -/
theorem obstructed_of_face (F : Subfield ℝ) (a κ : ℝ) (ha0 : 0 < a) (hκ0 : 0 < κ)
    (hκ2 : κ ^ 2 = a + 1) (haF : a ∈ F) (hκF : κ ∉ F) (P : LP2 ℝ) (htop : IsTop (0, 1) 1 P)
    (hface : faceAt (0, 1) 1 P =
      single (1, 1) (-a ^ 2) + single (-1, 1) (-a ^ 2) + single (0, 1) (-(2 * a ^ 2 + 4 * a))) :
    Obstructed F P := by
  set p : ℝ := -(a + 2) / a with hp
  set q : ℝ := 2 / a with hq
  set u : ℝ := p + q * κ with hu
  have ha : a ≠ 0 := ha0.ne'
  -- u och u' = p − qκ är rötterna till a u² + (2a+4) u + a
  have hprod : u * (p - q * κ) = 1 := by
    rw [hu, hp, hq]; field_simp; linear_combination (-4 : ℝ) * hκ2
  have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  have hroot : a * u ^ 2 + (2 * a + 4) * u + a = 0 := by
    rw [hu, hp, hq]; field_simp; linear_combination (4 : ℝ) * hκ2
  have hpF : p ∈ F := F.div_mem (F.neg_mem (F.add_mem haF (by
    have h := F.add_mem F.one_mem F.one_mem; rwa [one_add_one_eq_two] at h))) haF
  have hqF : q ∈ F := F.div_mem (by
    have h := F.add_mem F.one_mem F.one_mem; rwa [one_add_one_eq_two] at h) haF
  have hDF : κ ^ 2 ∈ F := by rw [hκ2]; exact F.add_mem haF F.one_mem
  have habs : |p + q * κ| ≠ |p - q * κ| := by
    intro h
    rcases abs_eq_abs.1 h with h | h
    · -- 2qκ = 0
      have : q * κ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · rw [hq] at h; exact (div_ne_zero two_ne_zero ha) h
      · exact hκ0.ne' h
    · -- p = 0
      have : p = 0 := by linarith
      rw [hp] at this
      exact (div_ne_zero (neg_ne_zero.2 (by linarith)) ha) this
  refine obstructed_of_root F (n := (0, 1)) (by decide) (k := 1) htop ?_
    (Units.mk0 u hu0) 1 ?_ (1, 0) ?_ ?_
  · intro h0
    have := congrArg (fun p : LP2 ℝ => p.coeff (1, 1)) h0
    simp only [hface] at this
    simp [coeff_add, coeff_single, Finsupp.single_apply] at this
    exact ha this
  · have hinv : u⁻¹ = p - q * κ := inv_eq_of_mul_eq_one_right hprod
    rw [hface]
    simp only [map_add, evP_single, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      Units.val_one, one_zpow, mul_one, zpow_one, zpow_neg, Units.val_inv_eq_inv_val, pow_zero]
    rw [hinv, hu, hp, hq]
    field_simp
    ring
  · intro s hs
    refine ⟨s.1, ?_⟩
    have : s.2 = 0 := by simpa [dot] using hs
    ext <;> simp [this]
  · intro j hj
    simp only [chi, zpow_one, zpow_zero, mul_one, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    exact quad_zpow_not_mem F hpF hqF hDF hκF habs hj

/-- **4.8² är Galois-hindrat** för varje `a ∈ F`, `a > 0`, med `κ = √(a+1) ∉ F`. -/
theorem trunc_obstructed (F : Subfield ℝ) (a κ : ℝ) (ha0 : 0 < a) (hκ0 : 0 < κ)
    (hκ2 : κ ^ 2 = a + 1) (haF : a ∈ F) (hκF : κ ∉ F) :
    Obstructed F (truncNet a).specPoly :=
  obstructed_of_face F a κ ha0 hκ0 hκ2 haF hκF _ (trunc_isTop a) (trunc_face a)

lemma sqrt2_not_mem_Q : Real.sqrt 2 ∉ Qsub := by
  intro h
  obtain ⟨q, hq⟩ := RingHom.mem_fieldRange.1 h
  have hirr : Irrational (Real.sqrt 2) := by
    simpa using (Nat.prime_two.irrational_sqrt)
  exact hirr ⟨q, by simpa using hq⟩

/-- **Konkret**: 4.8² med alla konduktanser 1 (`u² + 6u + 1`) är hindrat över `ℚ`. -/
theorem trunc_obstructed_rat : Obstructed Qsub (truncNet (1 : ℝ)).specPoly := by
  refine trunc_obstructed Qsub 1 (Real.sqrt 2) one_pos (Real.sqrt_pos.2 (by norm_num)) ?_
    (Subfield.one_mem _) sqrt2_not_mem_Q
  rw [Real.sq_sqrt (by norm_num)]; norm_num

theorem trunc_inF (F : Subfield ℝ) (a : ℝ) (haF : a ∈ F) : InF F (truncNet a) := by
  show ∀ e ∈ truncEdges a, e.cond ∈ F
  simp [truncEdges, haF, F.one_mem]

/-- **4.8², Sats 1** (konduktansnivå): för `a ∈ F`, `a > 0`, `√(a+1) ∉ F` når ingen följd av
lokala drag (delningsval i `F`) och torusbyten ett minimalt nät. -/
theorem trunc_sats1 (F : Subfield ℝ) (a κ : ℝ) (ha0 : 0 < a) (hκ0 : 0 < κ)
    (hκ2 : κ ^ 2 = a + 1) (haF : a ∈ F) (hκF : κ ∉ F) (IsMinimal : Net ℝ → Prop)
    (NotMin : ∀ G : Net ℝ, InF F G → Obstructed F G.specPoly → ¬ IsMinimal G)
    (G : Net ℝ)
    (hreach : Relation.ReflTransGen (fun G G' => LocalMove F G G' ∨ CoverStep G G') (truncNet a) G) :
    ¬ IsMinimal G :=
  sats1 F IsMinimal NotMin _ (trunc_inF F a haF) (trunc_obstructed F a κ ha0 hκ0 hκ2 haF hκF) G hreach

/-- **4.8², konkret** (`F = ℚ`, `a = 1`), med Lemma 4 som hypotes (`H4`, `H4deg`). -/
theorem trunc_sats1_rat (IsMinimal TwoDirections : Net ℝ → Prop)
    (H4 : ∀ G, IsMinimal G → TwoDirections G → SideSplits G)
    (H4deg : ∀ G, IsMinimal G → ¬ TwoDirections G → G.edges = [])
    (G : Net ℝ)
    (hreach : Relation.ReflTransGen (fun G G' => LocalMove Qsub G G' ∨ CoverStep G G')
      (truncNet 1) G) :
    ¬ IsMinimal G :=
  sats1 Qsub IsMinimal (notMin_of_H4 Qsub IsMinimal TwoDirections H4 H4deg) _
    (trunc_inF Qsub 1 (Subfield.one_mem _)) trunc_obstructed_rat G hreach

/-- **4.8², konkret**, med Schrijver-citatet och geometrin som hypoteser (som `sats_10_1_geo`). -/
theorem trunc_sats1_geo_rat (IsMinimal IsGeodesic : Net ℝ → Prop)
    (Schrijver : ∀ G, IsMinimal G →
      ∃ G', Relation.ReflTransGen (LocalMove Qsub) G G' ∧ IsGeodesic G')
    (Geo : ∀ G, IsGeodesic G → HasZigzags G) (G : Net ℝ)
    (hreach : Relation.ReflTransGen (fun G G' => LocalMove Qsub G G' ∨ CoverStep G G')
      (truncNet 1) G) :
    ¬ IsMinimal G :=
  sats1 Qsub IsMinimal (notMin_of_geo Qsub IsMinimal IsGeodesic Schrijver Geo) _
    (trunc_inF Qsub 1 (Subfield.one_mem _)) trunc_obstructed_rat G hreach

end GaloisUtv
