/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Geometry.Euclidean.DescartesCircle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Apollonian Group, Spin Representation, and Unipotent Binary Forms

Formalizes the integral Descartes quadratic form, the four Apollonian reflections
`apollonianS1`–`apollonianS4`, the Apollonian monoid `apollonianMonoid` and its
orientation-preserving submonoid `apollonianSOMonoid`, the spin anti-homomorphism
`spinMap : M₂(ℝ) → M₄(ℝ)` conjugated to `apollonianConj`, and the $\Gamma(2)$
unipotent descent theorem (`apollonianXi_exists_mem_SO`) yielding shifted binary
quadratic form values in the Apollonian orbit (`apollonian_shifted_quadForm_mem_orbit`).
-/

public section

namespace PaperLib

open Matrix

/-- The integral Descartes quadratic form
$F(a,b,c,d) = 2(a^2+b^2+c^2+d^2) - (a+b+c+d)^2$ over $\mathbb{Z}$. -/
@[expose] def descartesForm (v : Fin 4 → ℤ) : ℤ :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2

/-- The Descartes quadratic form over $\mathbb{R}$, equal to `2 * descartesQuadForm 2`. -/
@[expose] def descartesFormR (v : Fin 4 → ℝ) : ℝ :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2

theorem descartesFormR_eq_descartesQuadForm (v : Fin 4 → ℝ) :
    descartesFormR v = 2 * EuclideanGeometry.descartesQuadForm 2 v := by
  dsimp only [descartesFormR, EuclideanGeometry.descartesQuadForm]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  ring

/-- First Apollonian reflection $S_1$. -/
@[expose] def apollonianS1 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 2, 2, 2;
      0, 1, 0, 0;
      0, 0, 1, 0;
      0, 0, 0, 1]

/-- Second Apollonian reflection $S_2$. -/
@[expose] def apollonianS2 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     2, -1, 2, 2;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Third Apollonian reflection $S_3$. -/
@[expose] def apollonianS3 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     2, 2, -1, 2;
     0, 0, 0, 1]

/-- Fourth Apollonian reflection $S_4$. -/
@[expose] def apollonianS4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     2, 2, 2, -1]

theorem apollonianS1_sq : apollonianS1 * apollonianS1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [apollonianS1, Matrix.mul_apply, Fin.sum_univ_four]

theorem apollonianS2_sq : apollonianS2 * apollonianS2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [apollonianS2, Matrix.mul_apply, Fin.sum_univ_four]

theorem apollonianS3_sq : apollonianS3 * apollonianS3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [apollonianS3, Matrix.mul_apply, Fin.sum_univ_four]

theorem apollonianS4_sq : apollonianS4 * apollonianS4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [apollonianS4, Matrix.mul_apply, Fin.sum_univ_four]

theorem apollonianS1_preserves (v : Fin 4 → ℤ) :
    descartesForm (apollonianS1 *ᵥ v) = descartesForm v := by
  simp [descartesForm, apollonianS1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

theorem apollonianS2_preserves (v : Fin 4 → ℤ) :
    descartesForm (apollonianS2 *ᵥ v) = descartesForm v := by
  simp [descartesForm, apollonianS2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

theorem apollonianS3_preserves (v : Fin 4 → ℤ) :
    descartesForm (apollonianS3 *ᵥ v) = descartesForm v := by
  simp [descartesForm, apollonianS3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

theorem apollonianS4_preserves (v : Fin 4 → ℤ) :
    descartesForm (apollonianS4 *ᵥ v) = descartesForm v := by
  simp [descartesForm, apollonianS4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- The Apollonian group $\mathcal{A} = \langle S_1, S_2, S_3, S_4 \rangle$ as a submonoid
(since each $S_i^2 = I$). -/
@[expose] def apollonianMonoid : Submonoid (Matrix (Fin 4) (Fin 4) ℤ) :=
  Submonoid.closure {apollonianS1, apollonianS2, apollonianS3, apollonianS4}

/-- The orientation-preserving Apollonian subgroup
$\Gamma = \langle S_1 S_2, S_2 S_3, S_3 S_4 \rangle$. -/
@[expose] def apollonianSOMonoid : Submonoid (Matrix (Fin 4) (Fin 4) ℤ) :=
  Submonoid.closure
    {apollonianS1 * apollonianS2, apollonianS2 * apollonianS3, apollonianS3 * apollonianS4,
     apollonianS2 * apollonianS1, apollonianS3 * apollonianS2, apollonianS4 * apollonianS3}

theorem apollonianSOMonoid_le : apollonianSOMonoid ≤ apollonianMonoid := by
  rw [apollonianSOMonoid, Submonoid.closure_le]
  intro M hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))

theorem apollonianMonoid_preserves_descartesForm {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : M ∈ apollonianMonoid) (v : Fin 4 → ℤ) :
    descartesForm (M *ᵥ v) = descartesForm v := by
  induction hM using Submonoid.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact apollonianS1_preserves v
    · exact apollonianS2_preserves v
    · exact apollonianS3_preserves v
    · exact apollonianS4_preserves v
  | one => simp
  | mul x y _ _ ihx ihy =>
    rw [← Matrix.mulVec_mulVec, ihx (y *ᵥ v), ihy v]

/-- The orbit of curvatures generated by a root quadruple $v_0$ under `apollonianMonoid`. -/
@[expose] def apollonianOrbitCurvatures (v₀ : Fin 4 → ℤ) : Set ℤ :=
  { b : ℤ | ∃ g ∈ apollonianMonoid, ∃ i : Fin 4, (g *ᵥ v₀) i = b }

/-- Unipotent element $C_1 := S_4 S_3 \in \Gamma$. -/
@[expose] def apollonianC1 : Matrix (Fin 4) (Fin 4) ℤ := apollonianS4 * apollonianS3

/-- Unipotent element $C_2 := S_2 S_3 \in \Gamma$. -/
@[expose] def apollonianC2 : Matrix (Fin 4) (Fin 4) ℤ := apollonianS2 * apollonianS3

/-- Conjugation matrix $J$ over $\mathbb{R}$ diagonalizing the unipotent action. -/
@[expose] def apollonianJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 1, 0,  0, 0;
     -1, 1,  0, 0;
     -1, 1, -2, 1;
     -1, 0,  0, 1]

/-- Inverse of `apollonianJ` over $\mathbb{R}$. -/
@[expose] noncomputable def apollonianJInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![  1,   0,    0,   0;
       1,   1,    0,   0;
     1/2, 1/2, -1/2, 1/2;
       1,   0,    0,   1]

theorem apollonianJ_mul_inv : apollonianJ * apollonianJInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [apollonianJ, apollonianJInv, Matrix.mul_apply, Fin.sum_univ_four]; norm_num

/-- The spin map $\rho : \mathrm{M}_2(\mathbb{R}) \to \mathrm{M}_4(\mathbb{R})$
(restricting to an anti-homomorphism $\mathrm{SL}_2(\mathbb{R}) \to \mathrm{SL}_4(\mathbb{R})$). -/
@[expose] def spinMap (g : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, g 0 0 ^ 2, 2 * g 0 0 * g 1 0, g 1 0 ^ 2;
     0, g 0 0 * g 0 1, g 0 0 * g 1 1 + g 0 1 * g 1 0, g 1 0 * g 1 1;
     0, g 0 1 ^ 2, 2 * g 0 1 * g 1 1, g 1 1 ^ 2]

theorem spinMap_mul (g h : Matrix (Fin 2) (Fin 2) ℝ) :
    spinMap (g * h) = spinMap h * spinMap g := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinMap, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

/-- Explicit integer matrix $\xi(a, c, x, y)$ corresponding to
$J \rho(\begin{pmatrix} a & 2x \\ c & y \end{pmatrix}) J^{-1}$. -/
@[expose] def apollonianXi (a c x y : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     a^2 + a*c + c^2 - 1, a^2 + a*c, -a*c, a*c + c^2;
     a^2 + a*c + c^2 - 4*a*x - a*y - 2*c*x - 2*c*y + 4*x^2 + 2*x*y + y^2 - 1,
       a^2 + a*c - 4*a*x - a*y - 2*c*x + 4*x^2 + 2*x*y,
       -a*c + a*y + 2*c*x - 2*x*y,
       a*c + c^2 - a*y - 2*c*x - 2*c*y + 2*x*y + y^2;
     4*x^2 + 2*x*y + y^2 - 1, 4*x^2 + 2*x*y, -2*x*y, 2*x*y + y^2]

theorem apollonianXi_eq_conj_spinMap (a c x y : ℤ) :
    (apollonianXi a c x y).map (Int.cast : ℤ → ℝ) =
      apollonianJ * spinMap !![(a : ℝ), (2 * x : ℝ); (c : ℝ), (y : ℝ)] * apollonianJInv := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [apollonianXi, apollonianJ, spinMap, apollonianJInv,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma apollonianXi_mul_C1 (a c x y : ℤ) :
    apollonianXi (a + 2 * c) c (x + y) y = apollonianXi a c x y * apollonianC1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [apollonianXi, apollonianC1, apollonianS4, apollonianS3,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma apollonianXi_mul_C1_inv (a c x y : ℤ) :
    apollonianXi (a - 2 * c) c (x - y) y =
      apollonianXi a c x y * (apollonianS3 * apollonianS4) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [apollonianXi, apollonianS3, apollonianS4,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma apollonianXi_mul_C2 (a c x y : ℤ) :
    apollonianXi a (c + 2 * a) x (y + 4 * x) = apollonianXi a c x y * apollonianC2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [apollonianXi, apollonianC2, apollonianS2, apollonianS3,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma apollonianXi_mul_C2_inv (a c x y : ℤ) :
    apollonianXi a (c - 2 * a) x (y - 4 * x) =
      apollonianXi a c x y * (apollonianS3 * apollonianS2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [apollonianXi, apollonianS3, apollonianS2,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma apollonianXi_one : apollonianXi 1 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [apollonianXi]

private lemma apollonianXi_neg_one : apollonianXi (-1) 0 0 (-1) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [apollonianXi]

private lemma gcd_two_mul_add_right (x y k : ℤ) :
    Int.gcd (2 * (x + k * y)) y = Int.gcd (2 * x) y := by
  have heq : (2 * (x + k * y) : ℤ) = 2 * x + (2 * k) * y := by ring
  rw [heq, Int.gcd_add_mul_right_left]

private lemma gcd_two_mul_add_left (x y k : ℤ) :
    Int.gcd (2 * x) (y + k * (2 * x)) = Int.gcd (2 * x) y := by
  rw [Int.gcd_comm, Int.gcd_add_mul_right_left, Int.gcd_comm]

private lemma natAbs_sub_four_lt {x y : ℤ} (hsign : 0 ≤ x * y) (hlt : 2 * x.natAbs < y.natAbs)
    (hx : x ≠ 0) : (y - 4 * x).natAbs < y.natAbs := by
  zify at hlt ⊢
  rw [abs_lt]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0 <;> rcases lt_trichotomy y 0 with hy0 | rfl | hy0
  · simp only [abs_of_neg hx0, abs_of_neg hy0] at hlt ⊢; constructor <;> omega
  · simp only [abs_zero] at hlt; have := abs_nonneg x; omega
  · have : x * y < 0 := mul_neg_of_neg_of_pos hx0 hy0; omega
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact absurd rfl hx
  · have : x * y < 0 := mul_neg_of_pos_of_neg hx0 hy0; omega
  · simp only [abs_zero] at hlt; have := abs_nonneg x; omega
  · simp only [abs_of_pos hx0, abs_of_pos hy0] at hlt ⊢; constructor <;> omega

private lemma natAbs_sub_lt {x y : ℤ} (hsign : 0 ≤ x * y) (hgt : y.natAbs < 2 * x.natAbs)
    (hy : y ≠ 0) : (x - y).natAbs < x.natAbs := by
  zify at hgt ⊢
  rw [abs_lt]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0 <;> rcases lt_trichotomy y 0 with hy0 | rfl | hy0
  · simp only [abs_of_neg hx0, abs_of_neg hy0] at hgt ⊢; constructor <;> omega
  · exact absurd rfl hy
  · have : x * y < 0 := mul_neg_of_neg_of_pos hx0 hy0; omega
  · simp only [abs_zero] at hgt; have := abs_nonneg y; omega
  · exact absurd rfl hy
  · simp only [abs_zero] at hgt; have := abs_nonneg y; omega
  · have : x * y < 0 := mul_neg_of_pos_of_neg hx0 hy0; omega
  · exact absurd rfl hy
  · simp only [abs_of_pos hx0, abs_of_pos hy0] at hgt ⊢; constructor <;> omega

/-- For any coprime `(2 * x, y)`, Euclidean descent in $\Gamma(2)$ produces `a, c : ℤ`
with `a * y - 2 * x * c = 1` and `apollonianXi a c x y ∈ apollonianSOMonoid`. -/
theorem apollonianXi_exists_mem_SO (x y : ℤ) (hcop : Int.gcd (2 * x) y = 1) :
    ∃ a c : ℤ, a * y - 2 * x * c = 1 ∧ apollonianXi a c x y ∈ apollonianSOMonoid := by
  suffices h : ∀ n : ℕ, ∀ x y : ℤ, x.natAbs + y.natAbs ≤ n →
      Int.gcd (2 * x) y = 1 →
      ∃ a c : ℤ, a * y - 2 * x * c = 1 ∧ apollonianXi a c x y ∈ apollonianSOMonoid from
    h (x.natAbs + y.natAbs) x y le_rfl hcop
  intro n
  induction n with
  | zero =>
    intro x y hle hgcd
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    simp at hgcd
  | succ n ih =>
    intro x y hle hgcd
    by_cases hx0 : x = 0
    · subst hx0
      simp only [mul_zero, Int.gcd_zero_left] at hgcd
      rcases Int.natAbs_eq_iff.mp hgcd with h1 | h1 <;> rw [h1]
      · exact ⟨1, 0, by norm_num,
          by norm_num; rw [apollonianXi_one]; exact apollonianSOMonoid.one_mem⟩
      · exact ⟨-1, 0, by norm_num,
          by norm_num; rw [apollonianXi_neg_one]; exact apollonianSOMonoid.one_mem⟩
    · have hy0 : y ≠ 0 := by
        intro hy0; subst hy0
        simp only [Int.gcd_zero_right] at hgcd; omega
      have hne : 2 * x.natAbs ≠ y.natAbs := by
        intro heq
        have hdvd : (2 : ℤ) ∣ y := Int.ofNat_dvd_left.mpr ⟨x.natAbs, heq.symm⟩
        have h2 : 2 ∣ Int.gcd (2 * x) y :=
          Nat.dvd_gcd (Int.ofNat_dvd_left.mp ⟨x, rfl⟩) (Int.ofNat_dvd_left.mp hdvd)
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_cases hsign : 0 ≤ x * y
        · have hlt' := natAbs_sub_four_lt hsign hlt hx0
          have hdec : x.natAbs + (y - 4 * x).natAbs ≤ n := by omega
          have hgcd' : Int.gcd (2 * x) (y - 4 * x) = 1 := by
            have := gcd_two_mul_add_left x y (-2)
            rw [show y + (-2) * (2 * x) = y - 4 * x by ring] at this
            exact this.trans hgcd
          rcases ih x (y - 4 * x) hdec hgcd' with ⟨a, c, hdet, hmem⟩
          refine ⟨a, c + 2 * a, by linarith, ?_⟩
          have heq : apollonianXi a (c + 2 * a) x y =
              apollonianXi a c x (y - 4 * x) * apollonianC2 := by
            simpa [sub_add_cancel] using apollonianXi_mul_C2 a c x (y - 4 * x)
          rw [heq]
          exact apollonianSOMonoid.mul_mem hmem (Submonoid.subset_closure (by simp [apollonianC2]))
        · have hsign' : 0 ≤ (-x) * y := by linarith
          have hlt' : (y + 4 * x).natAbs < y.natAbs := by
            simpa [sub_eq_add_neg, mul_neg, neg_neg] using
              natAbs_sub_four_lt hsign' (by simpa using hlt) (neg_ne_zero.mpr hx0)
          have hdec : x.natAbs + (y + 4 * x).natAbs ≤ n := by omega
          have hgcd' : Int.gcd (2 * x) (y + 4 * x) = 1 := by
            have := gcd_two_mul_add_left x y 2
            rw [show y + 2 * (2 * x) = y + 4 * x by ring] at this
            exact this.trans hgcd
          rcases ih x (y + 4 * x) hdec hgcd' with ⟨a, c, hdet, hmem⟩
          refine ⟨a, c - 2 * a, by linarith, ?_⟩
          have heq : apollonianXi a (c - 2 * a) x y =
              apollonianXi a c x (y + 4 * x) * (apollonianS3 * apollonianS2) := by
            simpa [add_sub_cancel_right] using apollonianXi_mul_C2_inv a c x (y + 4 * x)
          rw [heq]
          exact apollonianSOMonoid.mul_mem hmem (Submonoid.subset_closure (by simp))
      · by_cases hsign : 0 ≤ x * y
        · have hgt' := natAbs_sub_lt hsign hgt hy0
          have hdec : (x - y).natAbs + y.natAbs ≤ n := by omega
          have hgcd' : Int.gcd (2 * (x - y)) y = 1 := by
            have := gcd_two_mul_add_right x y (-1)
            rw [show x + (-1) * y = x - y by ring] at this
            exact this.trans hgcd
          rcases ih (x - y) y hdec hgcd' with ⟨a, c, hdet, hmem⟩
          refine ⟨a + 2 * c, c, by linarith, ?_⟩
          have heq : apollonianXi (a + 2 * c) c x y =
              apollonianXi a c (x - y) y * apollonianC1 := by
            simpa [sub_add_cancel] using apollonianXi_mul_C1 a c (x - y) y
          rw [heq]
          exact apollonianSOMonoid.mul_mem hmem (Submonoid.subset_closure (by simp [apollonianC1]))
        · have hsign' : 0 ≤ x * (-y) := by linarith
          have hgt' : (x + y).natAbs < x.natAbs := by
            simpa [sub_neg_eq_add] using
              natAbs_sub_lt hsign' (by simpa using hgt) (neg_ne_zero.mpr hy0)
          have hdec : (x + y).natAbs + y.natAbs ≤ n := by omega
          have hgcd' : Int.gcd (2 * (x + y)) y = 1 := by
            have := gcd_two_mul_add_right x y 1
            rw [show x + 1 * y = x + y by ring] at this
            exact this.trans hgcd
          rcases ih (x + y) y hdec hgcd' with ⟨a, c, hdet, hmem⟩
          refine ⟨a - 2 * c, c, by linarith, ?_⟩
          have heq : apollonianXi (a - 2 * c) c x y =
              apollonianXi a c (x + y) y * (apollonianS3 * apollonianS4) := by
            simpa [add_sub_cancel_right] using apollonianXi_mul_C1_inv a c (x + y) y
          rw [heq]
          exact apollonianSOMonoid.mul_mem hmem (Submonoid.subset_closure (by simp))

/-- **Sarnak Shifted Binary Quadratic Form in Apollonian Orbits**:
Given any $\gamma \in \mathcal{A}$ and $v_0$ with `descartesForm v₀ = 0`, and any
$x, y \in \mathbb{Z}$ with $\gcd(2x, y) = 1$, the shifted binary quadratic form value
$4(v_0' + v_1') x^2 + 2(v_0' + v_1' - v_2' + v_3') x y + (v_0' + v_3') y^2 - v_0'$
(for $v' = \gamma v_0$) lies in `apollonianOrbitCurvatures v₀`. -/
theorem apollonian_shifted_quadForm_mem_orbit {v₀ : Fin 4 → ℤ} (_hv₀ : descartesForm v₀ = 0)
    {γ : Matrix (Fin 4) (Fin 4) ℤ} (hγ : γ ∈ apollonianMonoid)
    (x y : ℤ) (hcop : Int.gcd (2 * x) y = 1) :
    4 * ((γ *ᵥ v₀) 0 + (γ *ᵥ v₀) 1) * x ^ 2 +
      2 * ((γ *ᵥ v₀) 0 + (γ *ᵥ v₀) 1 - (γ *ᵥ v₀) 2 + (γ *ᵥ v₀) 3) * x * y +
      ((γ *ᵥ v₀) 0 + (γ *ᵥ v₀) 3) * y ^ 2 - (γ *ᵥ v₀) 0 ∈
      apollonianOrbitCurvatures v₀ := by
  rcases apollonianXi_exists_mem_SO x y hcop with ⟨a, c, _, hxi_mem⟩
  refine ⟨apollonianXi a c x y * γ, apollonianMonoid.mul_mem
    (apollonianSOMonoid_le hxi_mem) hγ, 3, ?_⟩
  rw [← Matrix.mulVec_mulVec]
  set w := γ *ᵥ v₀
  have hrow : (apollonianXi a c x y *ᵥ w) 3 =
      (4 * x ^ 2 + 2 * x * y + y ^ 2 - 1) * w 0 + (4 * x ^ 2 + 2 * x * y) * w 1 +
        (-2 * x * y) * w 2 + (2 * x * y + y ^ 2) * w 3 := by
    simp [apollonianXi, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hrow]
  ring

end PaperLib
