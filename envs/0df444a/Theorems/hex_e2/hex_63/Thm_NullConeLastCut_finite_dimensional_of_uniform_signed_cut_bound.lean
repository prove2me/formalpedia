-- Prove2me | Theorems.hex_e2.hex_63.Thm_NullConeLastCut_finite_dimensional_of_uniform_signed_cut_bound
-- name    : NullConeLastCut.finite_dimensional_of_uniform_signed_cut_bound
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:31:22.512201+00:00
-- url     : https://prove2.me/theorems/e263e563-7c97-513a-afcc-d0574c90c559
-- title:
--   Finite dimension from a uniform lower bound on signed complete-cycle cuts
-- statement:
--   Let $H$ be a complex vector space and let $Z(P)$ be a real signed amplitude on the finite subsets $P$ of a type $C$. Fix $c>0$ and $L\in\mathbb R$. Suppose that if $H$ is infinite-dimensional, there are infinitely many cycle labels and $Z(P)\le -c\,|P|$ on every nonempty finite set of them. Assume the common bound $L\le Z(P)$ on every nonempty finite cut. Then $H$ is finite-dimensional over $\mathbb C$.
-- source:
--   Quantitative consequence of the complete-cycle sign argument in Eq. (5.38) and the weaker signed lower-bound approach in Michael Basala's ClosedCuts.lean, https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/8a53ac06c587b2d8dfe75b91751a93554640bbc5/QuantGrav/Diamond/ClosedCuts.lean

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

theorem NullConeLastCut.finite_dimensional_of_uniform_signed_cut_bound
    {H Cycle : Type*} [AddCommGroup H] [Module ℂ H]
    (Z : Finset Cycle → ℝ) {margin lower : ℝ} (positive : 0 < margin)
    (infinitely_many_cycles : ¬ FiniteDimensional ℂ H → Infinite Cycle)
    (negative_growth : ¬ FiniteDimensional ℂ H →
      ∀ P : Finset Cycle, P.Nonempty → Z P ≤ -margin * (P.card : ℝ))
    (uniform_lower : ∀ P : Finset Cycle, P.Nonempty → lower ≤ Z P) :
    FiniteDimensional ℂ H := by sorry
