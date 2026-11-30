-- Prove2me | Theorems.hex_ec.hex_3d.Thm_SYK_CLT_quadraticGaussianLp_ae
-- name    : SYK.CLT.quadraticGaussianLp_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:07.08967+00:00
-- url     : https://prove2.me/theorems/ec3dd844-e888-551e-885a-2446a45dee9c
-- title:
--   CLT: quadratic Gaussian Lp ae
-- statement:
--   The CLT construction uses the quadratic Gaussian Lp ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticBridge.lean#L51-L69
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticBridge.lean#L51-L69

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_66.hex_4e.Def_SYK_CLT_Quadratic_GaussianQuadraticCLT
public import Definitions.hex_07.hex_23.Def_SYK_Probability_DistributionTransfer
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT

theorem SYK.CLT.quadraticGaussianLp_ae {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    (quadraticGaussianLp ι : (ι → ℝ) → ℝ) =ᵐ[gaussianCouplings ι]
      fun g => (Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, centeredGaussianSquare (g i) := by sorry
