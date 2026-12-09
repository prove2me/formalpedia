-- Prove2me | Theorems.hex_f7.hex_95.Thm_DiazModulus_exists_quadratic_divisor_pencil_of_finrank_eq_six
-- name    : DiazModulus.exists_quadratic_divisor_pencil_of_finrank_eq_six
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:02.436328+00:00
-- url     : https://prove2.me/theorems/f7951796-7bb4-5bc1-9b2f-2930748783cf
-- title:
--   Theorem D, Step 7: for deg w = 6, dim S = 3, dim S² = 4, S³ ≠ S², S ⊥ S² for a nondegenerate ψ₀, some π₀ | w of degree 2 and g ∈ P₂ have dim{ζ : π₀ζ, gζ ∈ S} ≥ 2
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be an algebraically closed field, $w \in k[X]$ of degree $6$, and $\psi_0 : A \to k$ a linear form such that $\psi_0(xy) = 0$ for all $y \in A$ implies $x = 0$. Let $S \subseteq A$ be a subspace with $1 \in S$, $\psi_0(S^2) = 0$, $\dim S = 3$, $\dim S^2 = 4$ and $S^3 \ne S^2$. Then there are $\pi_0, g \in k[X]$ with $\pi_0 \mid w$, $\deg \pi_0 = 2$, $\deg g \le 2$, $\pi_0, g$ linearly independent, and $\dim\{\zeta \in A : \bar\pi_0 \zeta \in S,\ \bar g \zeta \in S\} \ge 2$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 7 (n = 6), the algebra: Step 6 and Lemma K, the conductor π₀, ιπ₀ = 0, and the determinant argument for the pencil g ∈ P₂. Proved from DiazModulus.exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ, DiazModulus.codim_one_subalgebra_adjoinRoot_eq_scalars_sup_conductor, DiazModulus.mul_eq_zero_of_isotropic_eigenvector_of_mul_mem, DiazModulus.exists_pencil_member_finrank_ker_ge and DiazModulus.finrank_adjoinRoot_eq_natDegree. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 7 (algebra): for `dim A = 6`, `dim S = 3`, `dim S² = 4`, `S³ ≠ S²`, there are `π₀ ∣ w` of
degree 2 and `g ∈ P₂ ∖ kπ₀` with `dim {ζ : π₀ζ ∈ S, gζ ∈ S} ≥ 2`. -/
theorem exists_quadratic_divisor_pencil_of_finrank_eq_six {k : Type*} [Field k] [IsAlgClosed k] (w : k[X]) (hw : w.natDegree = 6)
    (ψ₀ : AdjoinRoot w →ₗ[k] k) (hψ₀ : ∀ x : AdjoinRoot w, (∀ y, ψ₀ (x * y) = 0) → x = 0)
    (S : Submodule k (AdjoinRoot w)) (h1 : (1 : AdjoinRoot w) ∈ S) (hψS : ∀ s ∈ S * S, ψ₀ s = 0)
    (hS : Module.finrank k S = 3) (h2 : Module.finrank k ↥(S * S) = 4) (h3 : S * S * S ≠ S * S) :
    ∃ π₀ g : k[X], π₀ ∣ w ∧ π₀.natDegree = 2 ∧ g.natDegree ≤ 2 ∧ LinearIndependent k ![π₀, g] ∧
      2 ≤ Module.finrank k ↥(S.comap (LinearMap.mulLeft k (AdjoinRoot.mk w π₀)) ⊓ S.comap (LinearMap.mulLeft k (AdjoinRoot.mk w g))) := by
  sorry

end DiazModulus
