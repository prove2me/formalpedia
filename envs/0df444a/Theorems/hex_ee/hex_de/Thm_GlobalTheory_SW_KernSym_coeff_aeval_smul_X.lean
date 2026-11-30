-- Prove2me | Theorems.hex_ee.hex_de.Thm_GlobalTheory_SW_KernSym_coeff_aeval_smul_X
-- name    : GlobalTheory.SW.KernSym.coeff_aeval_smul_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:45:19.269813+00:00
-- url     : https://prove2.me/theorems/eedef821-8516-5a2f-8c1d-f838c6f607f8
-- title:
--   Kern Sym: coeff aeval smul X
-- statement:
--   The Kern Sym construction uses the coeff aeval smul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivEqSumList.lean#L127-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivEqSumList.lean#L127-L146

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
variable {σ W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.SW.KernSym.coeff_aeval_smul_X [Fintype σ] (t : σ → ℂ) (Q : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m
      (MvPolynomial.aeval (fun s => t s • (MvPowerSeries.X s : MvPowerSeries σ ℂ)) Q) =
      (∏ s, t s ^ m s) * Q.coeff m := by sorry
