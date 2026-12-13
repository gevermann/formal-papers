/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Spectral Gap Transference on Finite Groups

Proves the finite-group Rayleigh-quotient spectral gap transference inequality
and its Cayley-averaging eigenvalue-gap corollary: if a finite group $G$ factors as
$G = H_0 H_1 \cdots H_{k-1}$ for subgroups $H_i \le G$, then combinatorial spectral
gaps on $(H_i, S \cap H_i)$ transfer to a combinatorial spectral gap on $(G, S)$
with loss bounded by $\min_{i < k} \frac{|S \cap H_i|}{|S|} \cdot \frac{\mathrm{gap}_i}{2 k^2}$.
-/

public section

namespace PaperLib

universe u

/-- Ordered product `h 0 * h 1 * ... * h (k - 1)` in a monoid. -/
@[expose] def finGroupProd {G : Type u} [Monoid G] : {k : ℕ} → (Fin k → G) → G
  | 0, _ => 1
  | _ + 1, h => h 0 * finGroupProd fun i ↦ h i.succ

private lemma sum_left_mul_eq {G : Type u} [Fintype G] [Group G] (a : G) (f : G → ℝ) :
    ∑ g : G, f (a * g) = ∑ g : G, f g :=
  Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ ↦ rfl)

private lemma inner_le_norm_sq {G : Type u} [Fintype G] [Group G] (s : G) (f : G → ℝ) :
    ∑ g : G, f (s * g) * f g ≤ ∑ g : G, f g ^ 2 := by
  have hdiff : 0 ≤ ∑ g : G, (f (s * g) - f g) ^ 2 :=
    Finset.sum_nonneg fun g _ ↦ sq_nonneg _
  have hexp : ∑ g : G, (f (s * g) - f g) ^ 2 =
      2 * ∑ g : G, f g ^ 2 - 2 * ∑ g : G, f (s * g) * f g := by
    have hpt : ∀ g : G, (f (s * g) - f g) ^ 2 =
        f (s * g) ^ 2 + f g ^ 2 - 2 * (f (s * g) * f g) := fun g ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_left_mul_eq s (fun g ↦ f g ^ 2)]
    ring
  linarith

private lemma diff_sq_identity {G : Type u} [Fintype G] [Group G] (g₀ : G) (f : G → ℝ) :
    ∑ g : G, (f (g₀⁻¹ * g) - f g) ^ 2 =
      2 * ∑ g : G, f g ^ 2 - 2 * ∑ g : G, f (g₀⁻¹ * g) * f g := by
  have hpt : ∀ g : G, (f (g₀⁻¹ * g) - f g) ^ 2 =
      f (g₀⁻¹ * g) ^ 2 + f g ^ 2 - 2 * (f (g₀⁻¹ * g) * f g) := fun g ↦ by ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_left_mul_eq g₀⁻¹ (fun g ↦ f g ^ 2)]
  ring

private lemma exists_shift_nonpos_inner {G : Type u} [Fintype G] [Group G]
    (f : G → ℝ) (hf0 : ∑ g : G, f g = 0) :
    ∃ g₀ : G, ∑ g : G, f (g₀⁻¹ * g) * f g ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hsum_pos : 0 < ∑ g₀ : G, ∑ g : G, f (g₀⁻¹ * g) * f g :=
    Finset.sum_pos (fun g₀ _ ↦ hpos g₀) Finset.univ_nonempty
  have hsum_zero : ∑ g₀ : G, ∑ g : G, f (g₀⁻¹ * g) * f g = 0 := by
    calc ∑ g₀ : G, ∑ g : G, f (g₀⁻¹ * g) * f g
        = ∑ g : G, ∑ g₀ : G, f (g₀⁻¹ * g) * f g := Finset.sum_comm
      _ = ∑ g : G, (∑ g₀ : G, f (g₀⁻¹ * g)) * f g := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ g : G, (∑ u : G, f u) * f g := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hin : ∑ g₀ : G, f (g₀⁻¹ * g) = ∑ u : G, f u :=
            Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight g)) _ _ (fun _ ↦ rfl)
          rw [hin]
      _ = 0 := by simp [hf0]
  linarith

private lemma diff_sq_finProd_le {G : Type u} [Fintype G] [Group G] :
    ∀ (k : ℕ) (h : Fin k → G) (f : G → ℝ),
      ∑ g : G, (f ((finGroupProd h)⁻¹ * g) - f g) ^ 2 ≤
        (k : ℝ) * ∑ i : Fin k, ∑ g : G, (f ((h i)⁻¹ * g) - f g) ^ 2
  | 0, h, f => by simp [finGroupProd]
  | k + 1, h, f => by
    by_cases hk0 : k = 0
    · subst hk0
      simp [finGroupProd]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      let t : G := finGroupProd fun i : Fin k ↦ h i.succ
      have hprod : (finGroupProd h)⁻¹ = t⁻¹ * (h 0)⁻¹ := by
        simp [finGroupProd, t, mul_inv_rev]
      have hpt : ∀ g : G, (f ((finGroupProd h)⁻¹ * g) - f g) ^ 2 ≤
          ((k + 1 : ℕ) : ℝ) *
            ((f ((h 0)⁻¹ * g) - f g) ^ 2 +
              (f (t⁻¹ * ((h 0)⁻¹ * g)) - f ((h 0)⁻¹ * g)) ^ 2 / (k : ℝ)) := by
        intro g
        let a := f ((h 0)⁻¹ * g) - f g
        let b := f (t⁻¹ * ((h 0)⁻¹ * g)) - f ((h 0)⁻¹ * g)
        have hsum_ab : f ((finGroupProd h)⁻¹ * g) - f g = a + b := by
          rw [hprod, mul_assoc]
          dsimp [a, b]
          ring
        rw [hsum_ab]
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hsq : 0 ≤ ((k : ℝ) * a - b) ^ 2 := sq_nonneg _
        have hle : (a + b) ^ 2 * (k : ℝ) ≤
            ((k : ℝ) + 1) * ((k : ℝ) * a ^ 2 + b ^ 2) := by nlinarith
        have hdiv : (a + b) ^ 2 ≤
            (((k : ℝ) + 1) * ((k : ℝ) * a ^ 2 + b ^ 2)) / (k : ℝ) :=
          (le_div_iff₀ hk_pos).mpr hle
        calc (a + b) ^ 2 ≤ (((k : ℝ) + 1) * ((k : ℝ) * a ^ 2 + b ^ 2)) / (k : ℝ) := hdiv
          _ = ((k + 1 : ℕ) : ℝ) * (a ^ 2 + b ^ 2 / (k : ℝ)) := by
              push_cast; field_simp
      have hshift : ∑ g : G, (f (t⁻¹ * ((h 0)⁻¹ * g)) - f ((h 0)⁻¹ * g)) ^ 2 =
          ∑ g : G, (f (t⁻¹ * g) - f g) ^ 2 :=
        sum_left_mul_eq (h 0)⁻¹ (fun g ↦ (f (t⁻¹ * g) - f g) ^ 2)
      have hih := diff_sq_finProd_le k (fun i : Fin k ↦ h i.succ) f
      calc ∑ g : G, (f ((finGroupProd h)⁻¹ * g) - f g) ^ 2
          ≤ ∑ g : G, ((k + 1 : ℕ) : ℝ) *
              ((f ((h 0)⁻¹ * g) - f g) ^ 2 +
                (f (t⁻¹ * ((h 0)⁻¹ * g)) - f ((h 0)⁻¹ * g)) ^ 2 / (k : ℝ)) :=
            Finset.sum_le_sum fun g _ ↦ hpt g
        _ = ((k + 1 : ℕ) : ℝ) *
              (∑ g : G, (f ((h 0)⁻¹ * g) - f g) ^ 2 +
                (∑ g : G, (f (t⁻¹ * ((h 0)⁻¹ * g)) - f ((h 0)⁻¹ * g)) ^ 2) / (k : ℝ)) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
        _ = ((k + 1 : ℕ) : ℝ) *
              (∑ g : G, (f ((h 0)⁻¹ * g) - f g) ^ 2 +
                (∑ g : G, (f (t⁻¹ * g) - f g) ^ 2) / (k : ℝ)) := by rw [hshift]
        _ ≤ ((k + 1 : ℕ) : ℝ) *
              (∑ g : G, (f ((h 0)⁻¹ * g) - f g) ^ 2 +
                ((k : ℝ) * ∑ i : Fin k, ∑ g : G, (f ((h i.succ)⁻¹ * g) - f g) ^ 2) / (k : ℝ)) := by
            gcongr
        _ = ((k + 1 : ℕ) : ℝ) *
              ∑ i : Fin (k + 1), ∑ g : G, (f ((h i)⁻¹ * g) - f g) ^ 2 := by
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
            rw [mul_div_cancel_left₀ _ hk_ne, ← Fin.sum_univ_succ (fun i : Fin (k + 1) ↦
              ∑ g : G, (f ((h i)⁻¹ * g) - f g) ^ 2)]

private lemma exists_factor_step_lb {G : Type u} [Fintype G] [Group G]
    (k : ℕ) (hk : 1 ≤ k) (h : Fin k → G) (f : G → ℝ)
    (hf_norm : 2 * ∑ g : G, f g ^ 2 ≤ ∑ g : G, (f ((finGroupProd h)⁻¹ * g) - f g) ^ 2) :
    ∃ i₀ : Fin k,
      2 * (∑ g : G, f g ^ 2) ≤ (k : ℝ) ^ 2 * ∑ g : G, (f ((h i₀)⁻¹ * g) - f g) ^ 2 := by
  have hle := diff_sq_finProd_le k h f
  by_contra hlt
  push Not at hlt
  have hsum : ∑ i : Fin k, (k : ℝ) ^ 2 * ∑ g : G, (f ((h i)⁻¹ * g) - f g) ^ 2 <
      ∑ _i : Fin k, 2 * ∑ g : G, f g ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i _ ↦ hlt i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  nlinarith

private lemma subgroup_avg_inv {G : Type u} [Group G]
    (H₀ : Subgroup G) [Fintype H₀] (f : G → ℝ) (y : H₀) (g : G) :
    (∑ x : H₀, f (x.val * (y.val * g))) / (Fintype.card H₀ : ℝ) =
      (∑ x : H₀, f (x.val * g)) / (Fintype.card H₀ : ℝ) := by
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight y) _ _ (fun x ↦ by simp [mul_assoc])

private lemma subgroup_orth_mean_zero {G : Type u} [Fintype G] [Group G]
    (H₀ : Subgroup G) [Fintype H₀] (u v : G → ℝ)
    (hu : ∀ x : H₀, ∀ g : G, u (x.val * g) = u g)
    (hv : ∀ g : G, ∑ x : H₀, v (x.val * g) = 0) :
    ∑ g : G, u g * v g = 0 := by
  have hH₀_pos : (0 : ℝ) < Fintype.card H₀ := Nat.cast_pos.mpr Fintype.card_pos
  have hN_sum : (Fintype.card H₀ : ℝ) * ∑ g : G, u g * v g = 0 := by
    calc (Fintype.card H₀ : ℝ) * ∑ g : G, u g * v g
        = ∑ _x : H₀, ∑ g : G, u g * v g := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ x : H₀, ∑ g : G, u (x.val * g) * v (x.val * g) :=
          Finset.sum_congr rfl fun x _ ↦ (sum_left_mul_eq x.val (fun g ↦ u g * v g)).symm
      _ = ∑ x : H₀, ∑ g : G, u g * v (x.val * g) :=
          Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun g _ ↦ by rw [hu x g]
      _ = ∑ g : G, u g * ∑ x : H₀, v (x.val * g) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ ↦ by rw [Finset.mul_sum]
      _ = 0 := by simp [hv]
  exact (mul_eq_zero.mp hN_sum).resolve_left hH₀_pos.ne'

private lemma subgroup_gap_lift {G : Type u} [Fintype G] [Group G]
    (H₀ : Subgroup G) [Fintype H₀] (S₀ : Finset G)
    (hS₀_sub : ∀ s ∈ S₀, s ∈ H₀) (γ : ℝ) (f₂ : G → ℝ)
    (hf₂_mean : ∀ g : G, ∑ x : H₀, f₂ (x.val * g) = 0)
    (hgap : ∀ φ : H₀ → ℝ, (∑ x : H₀, φ x = 0) →
      γ * ∑ x : H₀, φ x ^ 2 ≤
        ∑ x : H₀, φ x ^ 2 -
          (∑ s : S₀, ∑ x : H₀,
            φ ⟨s.val * x.val, H₀.mul_mem (hS₀_sub s.val s.property) x.property⟩ * φ x) /
            (S₀.card : ℝ)) :
    γ * ∑ g : G, f₂ g ^ 2 ≤
      ∑ g : G, f₂ g ^ 2 - (∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g) / (S₀.card : ℝ) := by
  have hH₀_pos : (0 : ℝ) < Fintype.card H₀ := Nat.cast_pos.mpr Fintype.card_pos
  let N : ℝ := Fintype.card H₀
  have hcoset : ∀ g : G,
      γ * ∑ x : H₀, f₂ (x.val * g) ^ 2 ≤
        ∑ x : H₀, f₂ (x.val * g) ^ 2 -
          (∑ s : S₀, ∑ x : H₀, f₂ (s.val * (x.val * g)) * f₂ (x.val * g)) / (S₀.card : ℝ) :=
    fun g ↦ by simpa [mul_assoc] using hgap (fun x ↦ f₂ (x.val * g)) (hf₂_mean g)
  have hsum_g := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset G)) ↦ hcoset g
  have hnorm_f₂ : ∑ g : G, ∑ x : H₀, f₂ (x.val * g) ^ 2 = N * ∑ g : G, f₂ g ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ x : H₀, ∑ g : G, f₂ (x.val * g) ^ 2
        = ∑ _x : H₀, ∑ g : G, f₂ g ^ 2 :=
          Finset.sum_congr rfl fun x _ ↦ sum_left_mul_eq x.val (fun g ↦ f₂ g ^ 2)
      _ = N * ∑ g : G, f₂ g ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hinner_f₂ : ∑ g : G, ∑ s : S₀, ∑ x : H₀, f₂ (s.val * (x.val * g)) * f₂ (x.val * g) =
      N * ∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g := by
    rw [Finset.sum_comm]
    calc ∑ s : S₀, ∑ g : G, ∑ x : H₀, f₂ (s.val * (x.val * g)) * f₂ (x.val * g)
        = ∑ s : S₀, ∑ x : H₀, ∑ g : G, f₂ (s.val * (x.val * g)) * f₂ (x.val * g) :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ = ∑ s : S₀, ∑ _x : H₀, ∑ g : G, f₂ (s.val * g) * f₂ g :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x _ ↦
            sum_left_mul_eq x.val (fun g ↦ f₂ (s.val * g) * f₂ g)
      _ = N * ∑ s : S₀, ∑ g : G, f₂ (s.val * g) * f₂ g := by
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          rfl
      _ = N * ∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g :=
          congrArg (N * ·) (Finset.sum_coe_sort S₀ (fun s ↦ ∑ g : G, f₂ (s * g) * f₂ g))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_g
  simp_rw [div_eq_mul_inv] at hsum_g
  rw [← Finset.sum_mul] at hsum_g
  simp_rw [← div_eq_mul_inv] at hsum_g
  rw [hnorm_f₂, hinner_f₂] at hsum_g
  have h1 : N * (γ * ∑ g : G, f₂ g ^ 2) ≤
      N * (∑ g : G, f₂ g ^ 2 - (∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g) / (S₀.card : ℝ)) := by
    calc N * (γ * ∑ g : G, f₂ g ^ 2) = γ * (N * ∑ g : G, f₂ g ^ 2) := by ring
      _ ≤ N * ∑ g : G, f₂ g ^ 2 -
            (N * ∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g) / (S₀.card : ℝ) := hsum_g
      _ = N * (∑ g : G, f₂ g ^ 2 -
            (∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g) / (S₀.card : ℝ)) := by ring
  exact le_of_mul_le_mul_left h1 hH₀_pos

private lemma subgroup_sub_eq_of_orth {G : Type u} [Fintype G] [Group G]
    (H₀ : Subgroup G) (f f₁ f₂ : G → ℝ)
    (hf_eq : ∀ g : G, f g = f₁ g + f₂ g)
    (hf₁_inv : ∀ x : H₀, ∀ g : G, f₁ (x.val * g) = f₁ g)
    (hf₁_orth : ∀ u : G → ℝ, (∀ x : H₀, ∀ g : G, u (x.val * g) = u g) →
      ∑ g : G, u g * f₂ g = 0)
    (s : G) (hsH : s ∈ H₀) :
    ∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g =
      ∑ g : G, f₂ g ^ 2 - ∑ g : G, f₂ (s * g) * f₂ g := by
  have hnorm_split : ∑ g : G, f g ^ 2 = ∑ g : G, f₁ g ^ 2 + ∑ g : G, f₂ g ^ 2 := by
    have hpt : ∀ g : G, f g ^ 2 = f₁ g ^ 2 + f₂ g ^ 2 + 2 * (f₁ g * f₂ g) := fun g ↦ by
      rw [hf_eq g]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hf₁_orth f₁ hf₁_inv, mul_zero, add_zero]
  have hinner_split : ∑ g : G, f (s * g) * f g =
      ∑ g : G, f₁ g ^ 2 + ∑ g : G, f₂ (s * g) * f₂ g := by
    have h1 : ∀ g : G, f₁ (s * g) = f₁ g := fun g ↦ hf₁_inv ⟨s, hsH⟩ g
    have hpt : ∀ g : G, f (s * g) * f g =
        f₁ g ^ 2 + f₂ (s * g) * f₂ g + f₁ g * f₂ g + f₁ (s * g) * f₂ (s * g) := fun g ↦ by
      rw [hf_eq (s * g), hf_eq g, h1 g]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hf₁_orth f₁ hf₁_inv, sum_left_mul_eq s (fun g ↦ f₁ g * f₂ g),
      hf₁_orth f₁ hf₁_inv, add_zero, add_zero]
  rw [hnorm_split, hinner_split]
  ring

/-- **Finite-Group Spectral Gap Transference (Rayleigh-Quotient Form)**:
Let $G$ be a finite group, $S \subseteq G$ a nonempty subset, and $H_0, \dots, H_{k-1} \le G$
($k \ge 1$) subgroups such that every $g \in G$ can be written as $g = h_0 \cdots h_{k-1}$
with $h_i \in H_i$. Suppose each $(H_i, S \cap H_i)$ has Rayleigh-quotient spectral gap
at least $\mathrm{gap}_i \ge 0$ on mean-zero functions on $H_i$. Then for every
mean-zero function $f : G \to \mathbb{R}$,
$$
\|f\|_2^2 - \frac{1}{|S|} \sum_{s \in S} \langle \pi(s) f, f \rangle
\ge \left( \min_{i < k} \frac{|S \cap H_i|}{|S|} \cdot \frac{\mathrm{gap}_i}{2 k^2} \right)
\|f\|_2^2.
$$ -/
theorem spectralGap_transference {G : Type u} [Fintype G] [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (k : ℕ) [NeZero k]
    (H : Fin k → Subgroup G) [∀ i, Fintype (H i)] [∀ i, DecidablePred (· ∈ H i)]
    (hgen : ∀ g : G, ∃ h : Fin k → G, (∀ i, h i ∈ H i) ∧ finGroupProd h = g)
    (gap : Fin k → ℝ) (hgap_nn : ∀ i, 0 ≤ gap i)
    (hgap : ∀ i : Fin k, ∀ φ : H i → ℝ, (∑ x : H i, φ x = 0) →
      (S.filter (· ∈ H i)).Nonempty →
      gap i * ∑ x : H i, φ x ^ 2 ≤
        ∑ x : H i, φ x ^ 2 -
          (∑ s : S.filter (· ∈ H i), ∑ x : H i,
            φ ⟨s.val * x.val, (H i).mul_mem (Finset.mem_filter.mp s.property).right x.property⟩ *
              φ x) /
            ((S.filter (· ∈ H i)).card : ℝ))
    (f : G → ℝ) (hf0 : ∑ g : G, f g = 0) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : Fin k ↦
        ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) * (gap i / (2 * (k : ℝ) ^ 2))) *
      ∑ g : G, f g ^ 2 ≤
      ∑ g : G, f g ^ 2 - (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hnorm_nn : 0 ≤ ∑ g : G, f g ^ 2 := Finset.sum_nonneg fun g _ ↦ sq_nonneg _
  have hrhs_nn : 0 ≤ ∑ g : G, f g ^ 2 - (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) := by
    have hsum_le : ∑ s ∈ S, ∑ g : G, f (s * g) * f g ≤ (S.card : ℝ) * ∑ g : G, f g ^ 2 := by
      calc ∑ s ∈ S, ∑ g : G, f (s * g) * f g
          ≤ ∑ _s ∈ S, ∑ g : G, f g ^ 2 := Finset.sum_le_sum fun s _ ↦ inner_le_norm_sq s f
        _ = (S.card : ℝ) * ∑ g : G, f g ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [sub_nonneg, div_le_iff₀ hS_pos]
    linarith
  rcases exists_shift_nonpos_inner f hf0 with ⟨g₀, hg₀⟩
  have hdiff_lb : 2 * ∑ g : G, f g ^ 2 ≤ ∑ g : G, (f (g₀⁻¹ * g) - f g) ^ 2 := by
    rw [diff_sq_identity]; linarith
  rcases hgen g₀ with ⟨h, hh, rfl⟩
  rcases exists_factor_step_lb k hk h f hdiff_lb with ⟨i₀, hi₀⟩
  let H₀ := H i₀
  let S₀ := S.filter (· ∈ H₀)
  by_cases hS₀ : S₀.Nonempty
  · have hS₀_pos : (0 : ℝ) < S₀.card := Nat.cast_pos.mpr hS₀.card_pos
    have hH₀_pos : (0 : ℝ) < Fintype.card H₀ := Nat.cast_pos.mpr Fintype.card_pos
    let f₁ : G → ℝ := fun g ↦ (∑ x : H₀, f (x.val * g)) / (Fintype.card H₀ : ℝ)
    let f₂ : G → ℝ := fun g ↦ f g - f₁ g
    have hf₁_inv : ∀ y : H₀, ∀ g : G, f₁ (y.val * g) = f₁ g :=
      fun y g ↦ subgroup_avg_inv H₀ f y g
    have hf₂_diff : ∀ g : G, f₂ ((h i₀)⁻¹ * g) - f₂ g = f ((h i₀)⁻¹ * g) - f g := by
      intro g
      have hy : f₁ ((h i₀)⁻¹ * g) = f₁ g := hf₁_inv ⟨(h i₀)⁻¹, H₀.inv_mem (hh i₀)⟩ g
      dsimp [f₂]; linarith
    have hf₂_lb : ∑ g : G, f g ^ 2 ≤ 2 * (k : ℝ) ^ 2 * ∑ g : G, f₂ g ^ 2 := by
      have h4 : ∑ g : G, (f ((h i₀)⁻¹ * g) - f g) ^ 2 ≤ 4 * ∑ g : G, f₂ g ^ 2 := by
        have hpt : ∀ g : G, (f ((h i₀)⁻¹ * g) - f g) ^ 2 ≤
            2 * f₂ ((h i₀)⁻¹ * g) ^ 2 + 2 * f₂ g ^ 2 := by
          intro g
          rw [← hf₂_diff g]
          have : 0 ≤ (f₂ ((h i₀)⁻¹ * g) + f₂ g) ^ 2 := sq_nonneg _
          linarith
        calc ∑ g : G, (f ((h i₀)⁻¹ * g) - f g) ^ 2
            ≤ ∑ g : G, (2 * f₂ ((h i₀)⁻¹ * g) ^ 2 + 2 * f₂ g ^ 2) :=
              Finset.sum_le_sum fun g _ ↦ hpt g
          _ = 2 * ∑ g : G, f₂ ((h i₀)⁻¹ * g) ^ 2 + 2 * ∑ g : G, f₂ g ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 4 * ∑ g : G, f₂ g ^ 2 := by
              rw [sum_left_mul_eq (h i₀)⁻¹ (fun g ↦ f₂ g ^ 2)]; ring
      nlinarith
    have hf₂_mean : ∀ g : G, ∑ x : H₀, f₂ (x.val * g) = 0 := by
      intro g
      have h1 : ∀ x : H₀, f₁ (x.val * g) = f₁ g := fun x ↦ hf₁_inv x g
      simp only [f₂, Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [f₁]
      rw [mul_div_cancel₀ _ hH₀_pos.ne']
      ring
    have hf₁_orth : ∀ u : G → ℝ, (∀ x : H₀, ∀ g : G, u (x.val * g) = u g) →
        ∑ g : G, u g * f₂ g = 0 :=
      fun u hu ↦ subgroup_orth_mean_zero H₀ u f₂ hu hf₂_mean
    have hgap_f₂ : gap i₀ * ∑ g : G, f₂ g ^ 2 ≤
        ∑ g : G, f₂ g ^ 2 - (∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g) / (S₀.card : ℝ) :=
      subgroup_gap_lift H₀ S₀ (fun s hs ↦ (Finset.mem_filter.mp hs).right) (gap i₀) f₂
        hf₂_mean (fun φ hφ ↦ hgap i₀ φ hφ hS₀)
    have hf_sub_eq : ∀ s ∈ S₀,
        ∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g =
          ∑ g : G, f₂ g ^ 2 - ∑ g : G, f₂ (s * g) * f₂ g := by
      intro s hs
      obtain ⟨_, hsH⟩ := Finset.mem_filter.mp hs
      exact subgroup_sub_eq_of_orth H₀ f f₁ f₂ (fun g ↦ by dsimp [f₂]; ring)
        hf₁_inv hf₁_orth s hsH
    have hS_split : ∑ s ∈ S, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) ≥
        ∑ s ∈ S₀, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) := by
      have hsub_nn : ∀ s ∈ S, 0 ≤ ∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g :=
        fun s _ ↦ sub_nonneg.mpr (inner_le_norm_sq s f)
      have hS_eq := Finset.sum_filter_add_sum_filter_not S (· ∈ H₀)
        (fun s ↦ ∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g)
      have hrest_nn : 0 ≤ ∑ s ∈ S.filter (fun s ↦ s ∉ H₀),
          (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) := by
        refine Finset.sum_nonneg fun s hs ↦ ?_
        obtain ⟨hsS, _⟩ := Finset.mem_filter.mp hs
        exact hsub_nn s hsS
      linarith
    have hS₀_sum : ∑ s ∈ S₀, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) =
        (S₀.card : ℝ) * ∑ g : G, f₂ g ^ 2 - ∑ s ∈ S₀, ∑ g : G, f₂ (s * g) * f₂ g := by
      rw [Finset.sum_congr rfl hf_sub_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hS₀_lb : (S₀.card : ℝ) * (gap i₀ * ∑ g : G, f₂ g ^ 2) ≤
        ∑ s ∈ S₀, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) := by
      rw [hS₀_sum]
      have := mul_le_mul_of_nonneg_left hgap_f₂ hS₀_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hS₀_pos.ne'] at this
      exact this
    have hS_total : (S₀.card : ℝ) * (gap i₀ / (2 * (k : ℝ) ^ 2) * ∑ g : G, f g ^ 2) ≤
        ∑ s ∈ S, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g) := by
      have hk2_pos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by positivity
      have hgap_f : gap i₀ / (2 * (k : ℝ) ^ 2) * ∑ g : G, f g ^ 2 ≤
          gap i₀ * ∑ g : G, f₂ g ^ 2 := by
        calc gap i₀ / (2 * (k : ℝ) ^ 2) * ∑ g : G, f g ^ 2
            = gap i₀ * ((∑ g : G, f g ^ 2) / (2 * (k : ℝ) ^ 2)) := by ring
          _ ≤ gap i₀ * ∑ g : G, f₂ g ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (hgap_nn i₀)
              rw [div_le_iff₀ hk2_pos]; linarith
      exact (mul_le_mul_of_nonneg_left hgap_f hS₀_pos.le).trans (hS₀_lb.trans hS_split)
    have hdiv : ((S₀.card : ℝ) / (S.card : ℝ) * (gap i₀ / (2 * (k : ℝ) ^ 2))) *
        ∑ g : G, f g ^ 2 ≤
        ∑ g : G, f g ^ 2 - (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) := by
      have hrhs_eq : ∑ g : G, f g ^ 2 - (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) =
          (∑ s ∈ S, (∑ g : G, f g ^ 2 - ∑ g : G, f (s * g) * f g)) / (S.card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hS_pos.ne']
      rw [hrhs_eq, show ((S₀.card : ℝ) / (S.card : ℝ) * (gap i₀ / (2 * (k : ℝ) ^ 2))) *
            ∑ g : G, f g ^ 2 =
          ((S₀.card : ℝ) * (gap i₀ / (2 * (k : ℝ) ^ 2) * ∑ g : G, f g ^ 2)) / (S.card : ℝ) by ring]
      exact div_le_div_of_nonneg_right hS_total hS_pos.le
    have hinf_le : (Finset.univ.inf' hk_ne fun i : Fin k ↦
          ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) * (gap i / (2 * (k : ℝ) ^ 2))) ≤
        ((S₀.card : ℝ) / (S.card : ℝ) * (gap i₀ / (2 * (k : ℝ) ^ 2))) :=
      Finset.inf'_le _ (Finset.mem_univ i₀)
    exact (mul_le_mul_of_nonneg_right hinf_le hnorm_nn).trans hdiv
  · have hcard0 : S₀.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS₀)
    have hinf_le : (Finset.univ.inf' hk_ne fun i : Fin k ↦
          ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) * (gap i / (2 * (k : ℝ) ^ 2))) ≤ 0 := by
      have hle := Finset.inf'_le (f := fun i : Fin k ↦
          ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) * (gap i / (2 * (k : ℝ) ^ 2)))
        (Finset.mem_univ i₀)
      have hcard0' : (S.filter (· ∈ H i₀)).card = 0 := hcard0
      exact hle.trans (by rw [hcard0']; norm_num)
    exact (mul_nonpos_of_nonpos_of_nonneg hinf_le hnorm_nn).trans hrhs_nn

/-- The normalized Cayley averaging operator
$(T_S f)(g) = \frac{1}{|S|} \sum_{s \in S} f(s g)$ on $G$. -/
@[expose] noncomputable def cayleyAvg {G : Type u} [Group G]
    (S : Finset G) (f : G → ℝ) (g : G) : ℝ :=
  (∑ s ∈ S, f (s * g)) / (S.card : ℝ)

/-- **Finite-Group Spectral Gap Transference (Eigenvalue Form)**:
If $\lambda_1'$ is an eigenvalue of `cayleyAvg S` corresponding to a nonzero mean-zero
eigenfunction $f : G \to \mathbb{R}$, and each $(H_i, S \cap H_i)$ has spectral gap
$1 - \lambda_{\mathrm{sub}}(i) \ge 0$ on mean-zero functions on $H_i$, then
$$
1 - \lambda_1' \ge \min_{i < k} \left( \frac{|S \cap H_i|}{|S|} \cdot
  \frac{1 - \lambda_{\mathrm{sub}}(i)}{2 k^2} \right).
$$ -/
theorem spectralGap_eigenvalue_transference {G : Type u} [Fintype G] [Group G]
    (S : Finset G) (hS_ne : S.Nonempty) (k : ℕ) [NeZero k]
    (H : Fin k → Subgroup G) [∀ i, Fintype (H i)] [∀ i, DecidablePred (· ∈ H i)]
    (hgen : ∀ g : G, ∃ h : Fin k → G, (∀ i, h i ∈ H i) ∧ finGroupProd h = g)
    (lamSub : Fin k → ℝ) (hlam_le : ∀ i, lamSub i ≤ 1)
    (hgap : ∀ i : Fin k, ∀ φ : H i → ℝ, (∑ x : H i, φ x = 0) →
      (S.filter (· ∈ H i)).Nonempty →
      (1 - lamSub i) * ∑ x : H i, φ x ^ 2 ≤
        ∑ x : H i, φ x ^ 2 -
          (∑ s : S.filter (· ∈ H i), ∑ x : H i,
            φ ⟨s.val * x.val, (H i).mul_mem (Finset.mem_filter.mp s.property).right x.property⟩ *
              φ x) /
            ((S.filter (· ∈ H i)).card : ℝ))
    (lam : ℝ) (f : G → ℝ) (hf_ne : ∃ g : G, f g ≠ 0) (hf0 : ∑ g : G, f g = 0)
    (heig : ∀ g : G, cayleyAvg S f g = lam * f g) :
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin k ↦
      ((S.filter (· ∈ H i)).card : ℝ) / (S.card : ℝ) *
        ((1 - lamSub i) / (2 * (k : ℝ) ^ 2))) ≤ 1 - lam := by
  have hmain := spectralGap_transference S hS_ne k H hgen (fun i ↦ 1 - lamSub i)
    (fun i ↦ sub_nonneg.mpr (hlam_le i)) hgap f hf0
  have hinner : (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ) =
      lam * ∑ g : G, f g ^ 2 := by
    calc (∑ s ∈ S, ∑ g : G, f (s * g) * f g) / (S.card : ℝ)
        = (∑ g : G, (∑ s ∈ S, f (s * g)) * f g) / (S.card : ℝ) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul]
      _ = ∑ g : G, cayleyAvg S f g * f g := by
          simp_rw [cayleyAvg, div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ g : G, (lam * f g) * f g := Finset.sum_congr rfl fun g _ ↦ by rw [heig g]
      _ = lam * ∑ g : G, f g ^ 2 := by
          simp_rw [mul_assoc, ← sq]
          rw [← Finset.mul_sum]
  rw [hinner, show ∑ g : G, f g ^ 2 - lam * ∑ g : G, f g ^ 2 =
    (1 - lam) * ∑ g : G, f g ^ 2 by ring] at hmain
  rcases hf_ne with ⟨g₀, hg₀⟩
  have hnorm_pos : 0 < ∑ g : G, f g ^ 2 :=
    Finset.sum_pos' (fun g _ ↦ sq_nonneg (f g)) ⟨g₀, Finset.mem_univ g₀, sq_pos_of_ne_zero hg₀⟩
  exact le_of_mul_le_mul_right hmain hnorm_pos

end PaperLib
