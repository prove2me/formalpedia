-- Prove2me | Theorems.hex_ec.hex_30.Thm_SYK_GaussianChaos_norm_sq_hermiteDegreeProjection
-- name    : SYK.GaussianChaos.norm_sq_hermiteDegreeProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:30.397375+00:00
-- url     : https://prove2.me/theorems/ec30a16c-ea85-52ac-bbe0-d81a85c023aa
-- title:
--   Gaussian Chaos: norm sq hermite Degree Projection
-- statement:
--   The squared norm of a homogeneous Hermite projection is its coefficient sum.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L460-L465
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L460-L465

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos

theorem SYK.GaussianChaos.norm_sq_hermiteDegreeProjection {ι : Type*} [Fintype ι]
    (r : ℕ) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    ‖hermiteDegreeProjection r f‖ ^ 2 =
      ∑ α ∈ multiIndicesOfDegree r, |⟪hermiteLp α, f⟫_ℝ| ^ 2 /
        ∏ i : ι, ((α i).factorial : ℝ) := by sorry
