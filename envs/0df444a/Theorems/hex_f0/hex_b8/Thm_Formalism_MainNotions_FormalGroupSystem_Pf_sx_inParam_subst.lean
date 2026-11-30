-- Prove2me | Theorems.hex_f0.hex_b8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_inParam_subst
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sx_inParam_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:28:55.761758+00:00
-- url     : https://prove2.me/theorems/f0b8fe29-22b1-57c8-b844-faa9b9bfde0d
-- title:
--   Pf: sx in Param subst
-- statement:
--   The Pf construction uses the sx in Param subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IntegralExpParamOfEquivZero.lean#L65-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IntegralExpParamOfEquivZero.lean#L65-L76

import Definitions.hex_98.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DworkExponentialRestrictions
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_36.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpParamOfEquivZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sx_inParam_subst {σ τ : Type} [Finite σ] [Finite τ] (a a' : σ → MvPowerSeries τ (K0 p))
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (ha' : ∀ i, MvPowerSeries.constantCoeff (a' i) = 0)
    (h : ∀ i, PowerSeries.subst (a' i) (logF p) = inParam p (a i)) (f : MvPowerSeries σ (K0 p)) :
    inParam p (MvPowerSeries.subst a f) = MvPowerSeries.subst a' (inParam p f) := by sorry
