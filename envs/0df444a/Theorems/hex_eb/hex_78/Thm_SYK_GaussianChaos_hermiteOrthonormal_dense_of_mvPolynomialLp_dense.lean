-- Prove2me | Theorems.hex_eb.hex_78.Thm_SYK_GaussianChaos_hermiteOrthonormal_dense_of_mvPolynomialLp_dense
-- name    : SYK.GaussianChaos.hermiteOrthonormal_dense_of_mvPolynomialLp_dense
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:59.000163+00:00
-- url     : https://prove2.me/theorems/eb78de47-7d90-5d14-80b4-11f09f558f7e
-- title:
--   Gaussian Chaos: hermite Orthonormal dense of mv Polynomial Lp dense
-- statement:
--   Polynomial density in Gaussian `L²` suffices for completeness of the
--   normalized Hermite products.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteDensity.lean#L212-L239
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteDensity.lean#L212-L239

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Mathlib.Algebra.Polynomial.Sequence
public import Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
set_option autoImplicit true
@[expose] public section
public section
open SYK SYK.GaussianChaos

theorem SYK.GaussianChaos.hermiteOrthonormal_dense_of_mvPolynomialLp_dense
    {ι : Type*} [Fintype ι]
    (hpoly : (Submodule.span ℝ (Set.range (mvPolynomialLp (ι := ι)))).topologicalClosure
      = ⊤) :
    (Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι)))).topologicalClosure
      = ⊤ := by sorry
