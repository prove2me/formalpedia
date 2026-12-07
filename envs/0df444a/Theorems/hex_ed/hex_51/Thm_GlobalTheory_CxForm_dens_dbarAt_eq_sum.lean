-- Prove2me | Theorems.hex_ed.hex_51.Thm_GlobalTheory_CxForm_dens_dbarAt_eq_sum
-- name    : GlobalTheory.CxForm.dens_dbarAt_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:19:11.391501+00:00
-- url     : https://prove2.me/theorems/ed51c6aa-cb40-51c3-bb90-c503c0ec93fa
-- title:
--   Cx Form: dens dbar At eq sum
-- statement:
--   The Cx Form construction uses the dens dbar At eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralReTopDegreeDensityDbarEqZero.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralReTopDegreeDensityDbarEqZero.lean#L31-L34

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7c.hex_9e.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_IntegralFderivApplyEqZero
import Definitions.hex_44.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralReTopDegreeDensityDbarEqZero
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
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.dens_dbarAt_eq_sum {n : ℕ} (F : V n → Alt n) (v : V n) :
    dens (dbarAt F v) = ∑ a, ∑ S, dbar (fun x => (bas n).repr (F x) S) v (coordVec a) * dens (dzb a * bas n S) := by sorry
