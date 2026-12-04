-- Prove2me | Theorems.hex_df.hex_e9.Thm_GlobalTheory_ColApprox_subst_exPt
-- name    : GlobalTheory.ColApprox.subst_exPt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:21.362981+00:00
-- url     : https://prove2.me/theorems/dfe94c12-0b54-5f39-ae3f-55d4966d1df3
-- title:
--   Col Approx: subst ex Pt
-- statement:
--   The Col Approx construction uses the subst ex Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L114-L116

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}
variable {v : AddValuation C (WithTop ℝ)} (L : LogFGL v d)

theorem GlobalTheory.ColApprox.subst_exPt {φ : τ → MvPowerSeries τ' C} (hφ : HasSubst φ) {w : Fin d → MvPowerSeries τ C} (hw : NC w)
    (e : Fin d) : subst φ (exPt L w e) = exPt L (fun i => subst φ (w i)) e := by sorry
