import LeanGalois.Obstruct
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Lemma B och en bro till invarianten `Obstructed`

* `quad_pow_not_mem`, `quad_zpow_not_mem` (**Lemma B.1, kvadratisk form**): om `κ ∉ F`, `κ² ∈ F`
  och `t = p + qκ`, `t' = p − qκ` har olika belopp, så är `t^m ∉ F` för alla `m ≥ 1`
  (och `t^j ∉ F` för alla heltal `j ≠ 0`).
* `pow_not_mem_of_conj` (**Lemma B.1, allmän form**): om `ρ ∈ ℝ` och `ρ' ∈ ℂ` är en rot till
  minimalpolynomet för `ρ` över `F` med `|ρ'| ≠ |ρ|`, så är `ρ^m ∉ F` för alla `m ≥ 1`.
* `obstructed_of_root`: en rot `(x, z)` till ett sidpolynom, där tecknet längs sidans riktning
  `s₀` ger ett tal vars alla heltalspotenser `≠ 0` ligger utanför `F`, ger `Obstructed F P`.
-/

noncomputable section

open LP2

namespace GaloisUtv

variable (F : Subfield ℝ)

/-- `(p + qκ)^m = A + Bκ` och `(p − qκ)^m = A − Bκ` med `A, B ∈ F`. -/
lemma pow_conj_gen {κ p q : ℝ} (hp : p ∈ F) (hq : q ∈ F) (hD : κ ^ 2 ∈ F) (m : ℕ) :
    ∃ A ∈ F, ∃ B ∈ F, (p + q * κ) ^ m = A + B * κ ∧ (p - q * κ) ^ m = A - B * κ := by
  induction m with
  | zero => exact ⟨1, F.one_mem, 0, F.zero_mem, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨A, hA, B, hB, h1, h2⟩ := ih
    refine ⟨A * p + B * q * κ ^ 2, F.add_mem (F.mul_mem hA hp) (F.mul_mem (F.mul_mem hB hq) hD),
      A * q + B * p, F.add_mem (F.mul_mem hA hq) (F.mul_mem hB hp), ?_, ?_⟩
    · rw [pow_succ, h1]; ring
    · rw [pow_succ, h2]; ring

/-- **Lemma B.1 (kvadratisk form).** -/
theorem quad_pow_not_mem {κ p q : ℝ} (hp : p ∈ F) (hq : q ∈ F) (hD : κ ^ 2 ∈ F)
    (hκF : κ ∉ F) (habs : |p + q * κ| ≠ |p - q * κ|) {m : ℕ} (hm : m ≠ 0) :
    (p + q * κ) ^ m ∉ F := by
  intro hmem
  obtain ⟨A, hA, B, hB, h1, h2⟩ := pow_conj_gen F hp hq hD m
  have hB0 : B = 0 := by
    by_contra hB0
    apply hκF
    have : κ = ((p + q * κ) ^ m - A) / B := by rw [h1]; field_simp; ring
    rw [this]; exact F.div_mem (F.sub_mem hmem hA) hB
  apply habs
  have he : (p + q * κ) ^ m = (p - q * κ) ^ m := by rw [h1, h2, hB0]; ring
  have := congrArg (fun x => |x|) he
  simp only [abs_pow] at this
  exact (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hm).1 this

/-- Heltalspotenser: `t^j ∉ F` för alla `j ≠ 0`. -/
theorem quad_zpow_not_mem {κ p q : ℝ} (hp : p ∈ F) (hq : q ∈ F) (hD : κ ^ 2 ∈ F)
    (hκF : κ ∉ F) (habs : |p + q * κ| ≠ |p - q * κ|) {j : ℤ} (hj : j ≠ 0) :
    (p + q * κ) ^ j ∉ F := by
  rcases Int.eq_nat_or_neg j with ⟨m, rfl | rfl⟩
  · have hm : m ≠ 0 := by rintro rfl; exact hj rfl
    rw [zpow_natCast]
    exact quad_pow_not_mem F hp hq hD hκF habs hm
  · have hm : m ≠ 0 := by rintro rfl; exact hj (by simp)
    rw [zpow_neg, zpow_natCast]
    intro h
    exact quad_pow_not_mem F hp hq hD hκF habs hm (by simpa using F.inv_mem h)

/-- **Lemma B.1 (allmän form).** Låt `ρ ∈ ℝ` och låt `ρ' ∈ ℂ` vara en rot till
minimalpolynomet för `ρ` över `F`, med `|ρ'| ≠ |ρ|`. Då är `ρ^m ∉ F` för alla `m ≥ 1`. -/
theorem pow_not_mem_of_conj (ρ : ℝ) (ρ' : ℂ)
    (hρ' : (minpoly F ρ).eval₂ ((algebraMap ℝ ℂ).comp F.subtype) ρ' = 0)
    (habs : ‖ρ'‖ ≠ |ρ|) {m : ℕ} (hm : m ≠ 0) : ρ ^ m ∉ F := by
  intro hmem
  set q : F := ⟨ρ ^ m, hmem⟩
  have hroot : Polynomial.aeval ρ (Polynomial.X ^ m - Polynomial.C q) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.2 rfl
  obtain ⟨r, hr⟩ := minpoly.dvd F ρ hroot
  have h' : (Polynomial.X ^ m - Polynomial.C q).eval₂ ((algebraMap ℝ ℂ).comp F.subtype) ρ' = 0 := by
    rw [hr, Polynomial.eval₂_mul, hρ', zero_mul]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, RingHom.comp_apply,
    Subfield.subtype_apply, sub_eq_zero] at h'
  apply habs
  have := congrArg (fun w : ℂ => ‖w‖) h'
  simp only [norm_pow, q] at this
  rw [show (algebraMap ℝ ℂ) (ρ ^ m) = ((ρ ^ m : ℝ) : ℂ) from rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_pow] at this
  exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) hm).1 this

/-- **Lemma B.2 (en rot till).** Har minimalpolynomet en annan reell rot `ρ' ≠ ρ` med samma
tecken som `ρ`, så är beloppen olika, och Lemma B.1 gäller. -/
theorem pow_not_mem_of_real_conj (ρ ρ' : ℝ)
    (hρ' : (minpoly F ρ).eval₂ F.subtype ρ' = 0) (hne : ρ' ≠ ρ) (hsign : 0 < ρ * ρ')
    {m : ℕ} (hm : m ≠ 0) : ρ ^ m ∉ F := by
  apply pow_not_mem_of_conj F ρ (ρ' : ℂ)
  · have : (minpoly F ρ).eval₂ ((algebraMap ℝ ℂ).comp F.subtype) (ρ' : ℂ) =
        algebraMap ℝ ℂ ((minpoly F ρ).eval₂ F.subtype ρ') := by
      rw [Polynomial.hom_eval₂]; rfl
    rw [this, hρ', map_zero]
  · rw [Complex.norm_real, Real.norm_eq_abs]
    intro h
    rcases abs_eq_abs.1 h with h | h
    · exact hne h
    · rw [h] at hsign; nlinarith [sq_nonneg ρ]
  · exact hm

/-- `χ(j • s) = χ(s)^j`. -/
lemma chi_smul (x z : ℝˣ) (s : ℤ × ℤ) (j : ℤ) : chi x z (j • s) = chi x z s ^ j := by
  simp only [chi, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← Units.val_zpow_eq_zpow_val, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm j, mul_comm j]

/-- **Bro till invarianten.** -/
theorem obstructed_of_root {P : LP2 ℝ} {n : ℤ × ℤ} (hn : n ≠ 0) {k : ℤ} (htop : IsTop n k P)
    (hf : faceAt n k P ≠ 0) (x z : ℝˣ) (hev : evP x z (faceAt n k P) = 0) (s₀ : ℤ × ℤ)
    (hdir : ∀ s : ℤ × ℤ, dot n s = 0 → ∃ j : ℤ, s = j • s₀)
    (hpow : ∀ j : ℤ, j ≠ 0 → chi x z s₀ ^ j ∉ F) : Obstructed F P := by
  refine ⟨n, hn, k, htop, hf, x, z, hev, fun s hs0 hsn => ?_⟩
  obtain ⟨j, rfl⟩ := hdir s hsn
  have hj : j ≠ 0 := by rintro rfl; exact hs0 (by simp)
  rw [chi_smul]
  exact hpow j hj

/-- För en primitiv normal `n = (n₁, n₂)` (`gcd = 1`) ligger varje `s` längs sidan på linjen
genom `(-n₂, n₁)`. -/
lemma dir_of_coprime (n : ℤ × ℤ) (h : IsCoprime n.1 n.2) (s : ℤ × ℤ) (hs : dot n s = 0) :
    ∃ j : ℤ, s = j • (-n.2, n.1) := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * s.2 - v * s.1, ?_⟩
  have hs' : n.1 * s.1 + n.2 * s.2 = 0 := hs
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination (-s.1) * huv + u * hs'
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination (-s.2) * huv + v * hs'

end GaloisUtv
