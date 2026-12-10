module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Linear Involvement Dimension Bound for Alternating Groups

This module states the Wagner / Feit–Tits / Kleidman–Liebeck lower bound on the dimension of a
general linear group over a prime field $\mathbb{F}_p$ involving an alternating group $A_k$
($k \ge 9$): if a subgroup of $\mathrm{GL}_s(\mathbb{F}_p)$ surjects onto $A_k$, then
$k \le s + 2$.

## Main declarations

All public declarations live in `namespace PaperLib.GroupTheory`:

- `alt_involvement_gl_dim_bound`: `megatheorem` stating that for a prime `p`, `9 ≤ k`, and any
  subgroup `H ≤ LinearMap.GeneralLinearGroup (ZMod p) (Fin s → ZMod p)` admitting a surjective
  homomorphism `φ : H →* alternatingGroup (Fin k)`, we have `k ≤ s + 2`.
- `alt_involvement_gl_dim_zero_impossible`: unconditional base-case witness under standard Lean
  axioms showing no subgroup of `GL_0(𝔽_p)` surjects onto `Alt(Fin 9)`.

## References

- A. Wagner, *An observation on the degrees of projective representations of the symmetric and
  alternating group over an arbitrary field*, Archiv der Mathematik **29** (1977), 583–589,
  DOI `10.1007/BF01220457`.
- W. Feit and J. Tits, *Projective representations of minimum degree of group extensions*,
  Canadian Journal of Mathematics **30** (1978), no. 5, 1092–1102,
  DOI `10.4153/CJM-1978-092-5`.
- P. B. Kleidman and M. W. Liebeck, *The Subgroup Structure of the Finite Classical Groups*,
  London Mathematical Society Lecture Note Series **129**, Cambridge University Press, 1990,
  Proposition 5.3.7, DOI `10.1017/CBO9780511629235`.
-/

public section

namespace PaperLib

namespace GroupTheory

/-- **Wagner / Feit–Tits / Kleidman–Liebeck Linear Involvement Bound**: if `p` is prime, `9 ≤ k`,
and `alternatingGroup (Fin k)` is involved in `GL_s(𝔽_p)` (i.e., some subgroup
`H ≤ LinearMap.GeneralLinearGroup (ZMod p) (Fin s → ZMod p)` admits a surjective homomorphism
onto `alternatingGroup (Fin k)`), then `k ≤ s + 2`.

References: A. Wagner (1977), DOI `10.1007/BF01220457`; W. Feit and J. Tits (1978),
DOI `10.4153/CJM-1978-092-5`; P. B. Kleidman and M. W. Liebeck (1990), Prop. 5.3.7,
DOI `10.1017/CBO9780511629235`. -/
megatheorem alt_involvement_gl_dim_bound {p s k : ℕ} (hp : p.Prime) (hk : 9 ≤ k)
    (H : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin s → ZMod p)))
    (φ : H →* alternatingGroup (Fin k)) (hφ : Function.Surjective φ) :
    k ≤ s + 2

/-- Unconditional base-case witness under standard Lean axioms: no subgroup of `GL_0(𝔽_2)`
surjects onto `alternatingGroup (Fin 9)`. -/
theorem alt_involvement_gl_dim_zero_impossible
    (H : Subgroup (LinearMap.GeneralLinearGroup (ZMod 2) (Fin 0 → ZMod 2)))
    (φ : H →* alternatingGroup (Fin 9)) :
    ¬ Function.Surjective φ := by
  intro hsurj
  let g : alternatingGroup (Fin 9) :=
    ⟨Equiv.swap (0 : Fin 9) 1 * Equiv.swap 1 2, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 9) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 9) ≠ 2)]
      decide⟩
  obtain ⟨x, hx⟩ := hsurj g
  have hx1 : x = 1 := Subsingleton.elim x 1
  rw [hx1, map_one] at hx
  have h0 : (1 : alternatingGroup (Fin 9)).1 (0 : Fin 9) = g.1 0 := congrArg (fun σ ↦ σ.1 0) hx
  revert h0
  decide

end GroupTheory

end PaperLib
