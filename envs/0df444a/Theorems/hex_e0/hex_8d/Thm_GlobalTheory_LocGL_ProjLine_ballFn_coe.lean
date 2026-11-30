-- Prove2me | Theorems.hex_e0.hex_8d.Thm_GlobalTheory_LocGL_ProjLine_ballFn_coe
-- name    : GlobalTheory.LocGL.ProjLine.ballFn_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:31:47.871313+00:00
-- url     : https://prove2.me/theorems/e08dfbc2-1b98-5b55-a4f4-3d46b957d780
-- title:
--   Proj Line: ball Fn coe
-- statement:
--   The Proj Line construction uses the ball Fn coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqSumBallFn.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqSumBallFn.lean#L28-L29

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel OnePoint
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k]
open Classical

theorem GlobalTheory.LocGL.ProjLine.ballFn_coe (a r x : k) :
    ballFn a r x = if valuation k (x - a) ≤ valuation k r then 1 else 0 := by sorry
