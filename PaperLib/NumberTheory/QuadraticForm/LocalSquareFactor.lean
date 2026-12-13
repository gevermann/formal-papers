/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local Square Factorization of Integral Binary Quadratic Forms

Proves that if an integral binary quadratic form $f(m, n) = A m^2 + 2 B m n + C n^2$
is primitive ($\gcd(A, B, C) = 1$) and $d \ge 1$ divides $A C - B^2$ (equivalently
$4 d \mid \mathrm{discrim}(f)$), then there exist integers $k, \ell$ with $\gcd(k, \ell, d) = 1$
such that $d \mid f(m, n) \implies d \mid (m k + n \ell)^2$.
-/

public section

namespace PaperLib

private lemma crt_pair {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (a₁ a₂ : ℤ) :
    ∃ x : ℤ, (q₁ : ℤ) ∣ x - a₁ ∧ (q₂ : ℤ) ∣ x - a₂ := by
  have hbez : (Nat.gcd q₁ q₂ : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ :=
    Nat.gcd_eq_gcd_ab q₁ q₂
  rw [hcop] at hbez
  norm_num at hbez
  refine ⟨a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂), ?_, ?_⟩
  · refine ⟨(a₂ - a₁) * Nat.gcdA q₁ q₂, ?_⟩
    calc a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) - a₁
        = a₁ * (((q₂ : ℤ) * Nat.gcdB q₁ q₂) - 1) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) := by ring
      _ = a₁ * (-((q₁ : ℤ) * Nat.gcdA q₁ q₂)) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) := by
          rw [show (q₂ : ℤ) * Nat.gcdB q₁ q₂ - 1 = -((q₁ : ℤ) * Nat.gcdA q₁ q₂) by linarith]
      _ = (q₁ : ℤ) * ((a₂ - a₁) * Nat.gcdA q₁ q₂) := by ring
  · refine ⟨(a₁ - a₂) * Nat.gcdB q₁ q₂, ?_⟩
    calc a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) - a₂
        = a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * (((q₁ : ℤ) * Nat.gcdA q₁ q₂) - 1) := by ring
      _ = a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * (-((q₂ : ℤ) * Nat.gcdB q₁ q₂)) := by
          rw [show (q₁ : ℤ) * Nat.gcdA q₁ q₂ - 1 = -((q₂ : ℤ) * Nat.gcdB q₁ q₂) by linarith]
      _ = (q₂ : ℤ) * ((a₁ - a₂) * Nat.gcdB q₁ q₂) := by ring

private lemma inv_mod_pow {p e : ℕ} (hp : Nat.Prime p) (X : ℤ) (hpX : ¬ (p : ℤ) ∣ X) :
    ∃ xInv : ℤ, (p ^ e : ℤ) ∣ X * xInv - 1 := by
  have hcop : Nat.Coprime X.natAbs (p ^ e) := by
    refine Nat.Coprime.pow_right e ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hpX (Int.ofNat_dvd_left.mpr h)).symm
  have hbez := Nat.gcd_eq_gcd_ab X.natAbs (p ^ e)
  rw [hcop] at hbez
  refine ⟨if 0 ≤ X then Nat.gcdA X.natAbs (p ^ e) else -Nat.gcdA X.natAbs (p ^ e),
    -Nat.gcdB X.natAbs (p ^ e), ?_⟩
  rcases le_or_gt 0 X with hX | hX
  · simp only [hX, ↓reduceIte]
    have hX' : (X.natAbs : ℤ) = X := Int.natAbs_of_nonneg hX
    rw [hX'] at hbez; push_cast at hbez; linarith
  · have hnot : ¬ 0 ≤ X := not_le.mpr hX
    simp only [hnot, ↓reduceIte]
    have hX' : (X.natAbs : ℤ) = -X := Int.ofNat_natAbs_of_nonpos hX.le
    rw [hX'] at hbez; push_cast at hbez; linarith

private lemma localSquareFactor_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (A B C : ℤ) (hprim : Int.gcd A (Int.gcd B C) = 1) (hd : (p ^ e : ℤ) ∣ A * C - B ^ 2) :
    ∃ k ℓ : ℤ, Int.gcd k (Int.gcd ℓ (p ^ e)) = 1 ∧
      ∀ m n : ℤ, (p ^ e : ℤ) ∣ A * m ^ 2 + 2 * B * m * n + C * n ^ 2 →
        (p ^ e : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
  have hpZ : (p : ℤ) ∣ (p ^ e : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
  by_cases hpA : (p : ℤ) ∣ A
  · have hpC : ¬ (p : ℤ) ∣ C := by
      intro hpC
      have hpB2 : (p : ℤ) ∣ B ^ 2 := by
        have h1 : (p : ℤ) ∣ A * C - B ^ 2 := dvd_trans hpZ hd
        have h2 : (p : ℤ) ∣ A * C := dvd_mul_of_dvd_left hpA C
        exact (dvd_sub_right h2).mp h1
      have hpB : (p : ℤ) ∣ B := by
        have hpB_nat : p ∣ B.natAbs ^ 2 := by
          rw [← Int.natAbs_pow]
          exact Int.ofNat_dvd_left.mp hpB2
        exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow hpB_nat)
      have hdvd_gcd : p ∣ Int.gcd A (Int.gcd B C) := by
        refine Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpA)
          (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpB) (Int.ofNat_dvd_left.mp hpC))
      rw [hprim] at hdvd_gcd
      exact hp.not_dvd_one hdvd_gcd
    rcases inv_mod_pow hp C hpC with ⟨cInv, hcInv⟩
    refine ⟨cInv * B, 1, by simp, fun m n hdiv ↦ ?_⟩
    have hmul : (p ^ e : ℤ) ∣ cInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) :=
      dvd_mul_of_dvd_right hdiv cInv
    have hAC : (p ^ e : ℤ) ∣ C * cInv * A - A := by
      have : C * cInv * A - A = (C * cInv - 1) * A := by ring
      rw [this]; exact dvd_mul_of_dvd_left hcInv A
    have hB2 : (p ^ e : ℤ) ∣ (cInv * B) ^ 2 - cInv * A := by
      have : (cInv * B) ^ 2 - cInv * A =
          cInv ^ 2 * (B ^ 2 - A * C) + cInv * (C * cInv * A - A) := by ring
      rw [this]
      refine dvd_add (dvd_mul_of_dvd_right (by
        have h' : B ^ 2 - A * C = -(A * C - B ^ 2) := by ring
        rw [h']; exact dvd_neg.mpr hd) _) (dvd_mul_of_dvd_right hAC _)
    have hdiff : (p ^ e : ℤ) ∣ (m * (cInv * B) + n * 1) ^ 2 -
        cInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) := by
      have : (m * (cInv * B) + n * 1) ^ 2 -
          cInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) =
          m ^ 2 * ((cInv * B) ^ 2 - cInv * A) - n ^ 2 * (C * cInv - 1) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hB2 _) (dvd_mul_of_dvd_right hcInv _)
    exact (dvd_sub_left hmul).mp hdiff
  · rcases inv_mod_pow hp A hpA with ⟨aInv, haInv⟩
    refine ⟨1, aInv * B, by simp, fun m n hdiv ↦ ?_⟩
    have hmul : (p ^ e : ℤ) ∣ aInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) :=
      dvd_mul_of_dvd_right hdiv aInv
    have hAC : (p ^ e : ℤ) ∣ A * aInv * C - C := by
      have : A * aInv * C - C = (A * aInv - 1) * C := by ring
      rw [this]; exact dvd_mul_of_dvd_left haInv C
    have hB2 : (p ^ e : ℤ) ∣ (aInv * B) ^ 2 - aInv * C := by
      have : (aInv * B) ^ 2 - aInv * C =
          aInv ^ 2 * (B ^ 2 - A * C) + aInv * (A * aInv * C - C) := by ring
      rw [this]
      refine dvd_add (dvd_mul_of_dvd_right (by
        have h' : B ^ 2 - A * C = -(A * C - B ^ 2) := by ring
        rw [h']; exact dvd_neg.mpr hd) _) (dvd_mul_of_dvd_right hAC _)
    have hdiff : (p ^ e : ℤ) ∣ (m * 1 + n * (aInv * B)) ^ 2 -
        aInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) := by
      have : (m * 1 + n * (aInv * B)) ^ 2 -
          aInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) =
          n ^ 2 * ((aInv * B) ^ 2 - aInv * C) - m ^ 2 * (A * aInv - 1) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hB2 _) (dvd_mul_of_dvd_right haInv _)
    exact (dvd_sub_left hmul).mp hdiff

private lemma coprime_three_mul {a b : ℤ} {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (h1 : Int.gcd a (Int.gcd b q₁) = 1) (h2 : Int.gcd a (Int.gcd b q₂) = 1) :
    Int.gcd a (Int.gcd b (q₁ * q₂)) = 1 := by
  by_contra hne
  let g := Int.gcd a (Int.gcd b (q₁ * q₂))
  have hq_pos : 0 < ((q₁ : ℤ) * (q₂ : ℤ)).natAbs := by
    rw [Int.natAbs_pos, ne_eq, mul_eq_zero, Int.natCast_eq_zero, not_or]
    exact ⟨by omega, by omega⟩
  have hg_pos : 0 < g :=
    Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hq_pos)
  have hg_gt : 1 < g := Nat.lt_of_le_of_ne hg_pos (Ne.symm hne)
  let p := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hg_gt.ne'
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpa : (p : ℤ) ∣ a := Int.ofNat_dvd_left.mpr (dvd_trans hpg (Nat.gcd_dvd_left _ _))
  have hpbq : p ∣ Int.gcd b (q₁ * q₂) := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpb : (p : ℤ) ∣ b := Int.ofNat_dvd_left.mpr (dvd_trans hpbq (Nat.gcd_dvd_left _ _))
  have hpq : p ∣ q₁ * q₂ := dvd_trans hpbq (Nat.gcd_dvd_right _ _)
  rcases hp.dvd_mul.mp hpq with hp1 | hp2
  · have hpd : p ∣ Int.gcd a (Int.gcd b q₁) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpa) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpb) hp1)
    rw [h1] at hpd
    exact hp.not_dvd_one hpd
  · have hpd : p ∣ Int.gcd a (Int.gcd b q₂) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpa) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpb) hp2)
    rw [h2] at hpd
    exact hp.not_dvd_one hpd

private lemma gcd_three_of_congr {k ℓ k₁ ℓ₁ : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hk : (q : ℤ) ∣ k - k₁) (hℓ : (q : ℤ) ∣ ℓ - ℓ₁)
    (hgcd : Int.gcd k₁ (Int.gcd ℓ₁ q) = 1) :
    Int.gcd k (Int.gcd ℓ q) = 1 := by
  by_contra hne
  let g := Int.gcd k (Int.gcd ℓ q)
  have hg_pos : 0 < g :=
    Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hq)
  let r := g.minFac
  have hr : Nat.Prime r := Nat.minFac_prime hne
  have hrg : r ∣ g := Nat.minFac_dvd g
  have hrk : (r : ℤ) ∣ k := Int.ofNat_dvd_left.mpr (dvd_trans hrg (Nat.gcd_dvd_left _ _))
  have hrℓq : r ∣ Int.gcd ℓ q := dvd_trans hrg (Nat.gcd_dvd_right _ _)
  have hrℓ : (r : ℤ) ∣ ℓ := Int.ofNat_dvd_left.mpr (dvd_trans hrℓq (Nat.gcd_dvd_left _ _))
  have hrq : r ∣ q := dvd_trans hrℓq (Nat.gcd_dvd_right _ _)
  have hrk₁ : (r : ℤ) ∣ k₁ := (dvd_sub_right hrk).mp (dvd_trans (Int.ofNat_dvd.mpr hrq) hk)
  have hrℓ₁ : (r : ℤ) ∣ ℓ₁ := (dvd_sub_right hrℓ).mp (dvd_trans (Int.ofNat_dvd.mpr hrq) hℓ)
  have hrd : r ∣ Int.gcd k₁ (Int.gcd ℓ₁ q) :=
    Nat.dvd_gcd (Int.ofNat_dvd_left.mp hrk₁) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hrℓ₁) hrq)
  rw [hgcd] at hrd
  exact hr.not_dvd_one hrd

private lemma sq_lin_dvd_of_congr {k ℓ k₁ ℓ₁ m n : ℤ} {q : ℕ}
    (hk : (q : ℤ) ∣ k - k₁) (hℓ : (q : ℤ) ∣ ℓ - ℓ₁)
    (hdiv : (q : ℤ) ∣ (m * k₁ + n * ℓ₁) ^ 2) :
    (q : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
  have hlin : (q : ℤ) ∣ (m * k + n * ℓ) - (m * k₁ + n * ℓ₁) := by
    have : (m * k + n * ℓ) - (m * k₁ + n * ℓ₁) = m * (k - k₁) + n * (ℓ - ℓ₁) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hk m) (dvd_mul_of_dvd_right hℓ n)
  have hdiff : (q : ℤ) ∣ (m * k + n * ℓ) ^ 2 - (m * k₁ + n * ℓ₁) ^ 2 := by
    have : (m * k + n * ℓ) ^ 2 - (m * k₁ + n * ℓ₁) ^ 2 =
        ((m * k + n * ℓ) - (m * k₁ + n * ℓ₁)) * ((m * k + n * ℓ) + (m * k₁ + n * ℓ₁)) := by
      ring
    rw [this]
    exact dvd_mul_of_dvd_left hlin _
  exact (dvd_sub_left hdiv).mp hdiff

/-- **Local Square Factorization of Primitive Forms**:
Fix $(A, B, C) = 1$ and $d \ge 1$ with $d \mid A C - B^2$. Then there exist integers
$k, \ell$ with $\gcd(k, \ell, d) = 1$ such that whenever $d \mid A m^2 + 2 B m n + C n^2$,
we have $d \mid (m k + n \ell)^2$. -/
theorem exists_coprime_linear_sq_dvd_of_dvd_form (A B C : ℤ) (d : ℕ) (hd_pos : 1 ≤ d)
    (hprim : Int.gcd A (Int.gcd B C) = 1) (hd : (d : ℤ) ∣ A * C - B ^ 2) :
    ∃ k ℓ : ℤ, Int.gcd k (Int.gcd ℓ d) = 1 ∧
      ∀ m n : ℤ, (d : ℤ) ∣ A * m ^ 2 + 2 * B * m * n + C * n ^ 2 →
        (d : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      exact ⟨1, 0, by simp, fun m n _ ↦ one_dvd _⟩
    · have hd_gt : 1 < d := Nat.lt_of_le_of_ne hd_pos (Ne.symm hd1)
      let p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      let e := d.factorization p
      have he_pos : 1 ≤ e :=
        Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
      let q₁ := p ^ e
      let q₂ := d / q₁
      have hq₁_dvd : q₁ ∣ d := Nat.ordProj_dvd d p
      have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow _ _ hp.pos
      have hd_eq : q₁ * q₂ = d := Nat.mul_div_cancel' hq₁_dvd
      have hq₂_pos : 1 ≤ q₂ :=
        Nat.one_le_iff_ne_zero.mpr (by intro h0; rw [h0, mul_zero] at hd_eq; omega)
      have hcop : Nat.Coprime q₁ q₂ := by
        refine Nat.Coprime.pow_left e ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
      have hq₂_lt : q₂ < d := by
        have h1 : 1 < q₁ := Nat.one_lt_pow (by omega) hp.one_lt
        calc q₂ = 1 * q₂ := (one_mul _).symm
          _ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_right h1 hq₂_pos
          _ = d := hd_eq
      have hd1' : (q₁ : ℤ) ∣ A * C - B ^ 2 :=
        dvd_trans (Int.ofNat_dvd.mpr hq₁_dvd) hd
      have hd2' : (q₂ : ℤ) ∣ A * C - B ^ 2 :=
        dvd_trans (Int.ofNat_dvd.mpr ⟨q₁, by rw [mul_comm, hd_eq]⟩) hd
      rcases localSquareFactor_prime_pow hp he_pos A B C hprim hd1' with ⟨k₁, ℓ₁, hgcd1, hk1⟩
      rcases ih q₂ hq₂_lt hq₂_pos hd2' with ⟨k₂, ℓ₂, hgcd2, hk2⟩
      rcases crt_pair hcop k₁ k₂ with ⟨k, hk_q₁, hk_q₂⟩
      rcases crt_pair hcop ℓ₁ ℓ₂ with ⟨ℓ, hℓ_q₁, hℓ_q₂⟩
      refine ⟨k, ℓ, ?_, fun m n hdiv ↦ ?_⟩
      · have hg1 := gcd_three_of_congr hq₁_pos hk_q₁ hℓ_q₁ hgcd1
        have hg2 := gcd_three_of_congr hq₂_pos hk_q₂ hℓ_q₂ hgcd2
        rw [← hd_eq]
        exact coprime_three_mul hq₁_pos hq₂_pos hg1 hg2
      · have hdiv1 : (q₁ : ℤ) ∣ (m * k + n * ℓ) ^ 2 :=
          sq_lin_dvd_of_congr hk_q₁ hℓ_q₁
            (hk1 m n (dvd_trans (Int.ofNat_dvd.mpr hq₁_dvd) hdiv))
        have hdiv2 : (q₂ : ℤ) ∣ (m * k + n * ℓ) ^ 2 :=
          sq_lin_dvd_of_congr hk_q₂ hℓ_q₂
            (hk2 m n (dvd_trans (Int.ofNat_dvd.mpr ⟨q₁, by rw [mul_comm, hd_eq]⟩) hdiv))
        have hbez : (1 : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ := by
          have h := Nat.gcd_eq_gcd_ab q₁ q₂
          rw [hcop] at h
          exact mod_cast h
        rcases hdiv1 with ⟨u₁, hu₁⟩
        rcases hdiv2 with ⟨u₂, hu₂⟩
        rw [← hd_eq]
        refine ⟨u₂ * Nat.gcdA q₁ q₂ + u₁ * Nat.gcdB q₁ q₂, ?_⟩
        push_cast
        calc (m * k + n * ℓ) ^ 2
            = (m * k + n * ℓ) ^ 2 *
                ((q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂) := by
              rw [← hbez]; simp
          _ = (m * k + n * ℓ) ^ 2 * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) +
              (m * k + n * ℓ) ^ 2 * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) := by ring
          _ = ((q₂ : ℤ) * u₂) * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) +
              ((q₁ : ℤ) * u₁) * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) := by
              nth_rw 1 [hu₂]; rw [hu₁]
          _ = (q₁ : ℤ) * (q₂ : ℤ) * (u₂ * Nat.gcdA q₁ q₂ + u₁ * Nat.gcdB q₁ q₂) := by ring

/-- **Local Square Factorization for `TauCeti.BinaryQuadraticForm ℤ`**:
If `f` is primitive with even middle coefficient `2 ∣ f.b` and `4 * d ∣ f.discrim`,
then there exist `k, ℓ : ℤ` with `gcd(k, ℓ, d) = 1` such that `d ∣ f(m, n)` implies
`d ∣ (m * k + n * ℓ)^2`. -/
theorem exists_coprime_linear_sq_dvd_of_binaryQuadraticForm
    (f : TauCeti.BinaryQuadraticForm ℤ) (d : ℕ) (hd_pos : 1 ≤ d)
    (hb : 2 ∣ f.b) (hprim : f.IsPrimitive) (hd : (4 * (d : ℤ)) ∣ f.discrim) :
    ∃ k ℓ : ℤ, Int.gcd k (Int.gcd ℓ d) = 1 ∧
      ∀ m n : ℤ, (d : ℤ) ∣ f.a * m ^ 2 + f.b * m * n + f.c * n ^ 2 →
        (d : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
  rcases hb with ⟨B, hB⟩
  have hprim' : Int.gcd f.a (Int.gcd B f.c) = 1 := by
    by_contra hne
    have hpos : 0 < Int.gcd f.a (Int.gcd B f.c) := by
      rw [TauCeti.BinaryQuadraticForm.isPrimitive_iff,
        TauCeti.BinaryQuadraticForm.content_def, hB] at hprim
      by_contra h0
      have h0' : Int.gcd f.a (Int.gcd B f.c) = 0 := by omega
      have ha0 : f.a = 0 := by
        have := Nat.gcd_eq_zero_iff.mp h0'
        exact Int.natAbs_eq_zero.mp this.left
      have hbc0 : Int.gcd B f.c = 0 := (Nat.gcd_eq_zero_iff.mp h0').right
      have hb0 : B = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hbc0).left
      have hc0 : f.c = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hbc0).right
      simp [ha0, hb0, hc0] at hprim
    let g := Int.gcd f.a (Int.gcd B f.c)
    have hg_gt : 1 < g := Nat.lt_of_le_of_ne hpos (Ne.symm hne)
    let p := g.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hg_gt.ne'
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hpa : p ∣ f.a.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpbc : p ∣ Int.gcd B f.c := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpb : p ∣ B.natAbs := dvd_trans hpbc (Nat.gcd_dvd_left _ _)
    have hpc : p ∣ f.c.natAbs := dvd_trans hpbc (Nat.gcd_dvd_right _ _)
    have hpb2 : p ∣ (2 * B).natAbs := by
      rw [Int.natAbs_mul]
      exact dvd_mul_of_dvd_right hpb _
    have hpd : p ∣ f.content := by
      rw [TauCeti.BinaryQuadraticForm.content_def, hB]
      exact Nat.dvd_gcd hpa (Nat.dvd_gcd hpb2 hpc)
    rw [TauCeti.BinaryQuadraticForm.isPrimitive_iff] at hprim
    rw [hprim] at hpd
    exact hp.not_dvd_one hpd
  have hd' : (d : ℤ) ∣ f.a * f.c - B ^ 2 := by
    rcases hd with ⟨u, hu⟩
    have hdisc : f.discrim = 4 * B ^ 2 - 4 * f.a * f.c := by
      rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim, hB]; ring
    rw [hdisc] at hu
    refine ⟨-u, ?_⟩
    linarith
  simpa [hB, mul_assoc] using exists_coprime_linear_sq_dvd_of_dvd_form f.a B f.c d hd_pos hprim' hd'

end PaperLib
