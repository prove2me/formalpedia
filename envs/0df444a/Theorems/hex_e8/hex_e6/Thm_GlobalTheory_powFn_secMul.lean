-- Prove2me | Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
-- name    : GlobalTheory.powFn_secMul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:16:25.775818+00:00
-- url     : https://prove2.me/theorems/e8e6aeb8-1393-4c6b-b566-4c2422414867
-- title:
--   Global Theory: pow Fn sec Mul
-- statement:
--   The Global Theory construction uses the pow Fn sec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L209-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L209-L210

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {l m n : ℕ}

theorem GlobalTheory.powFn_secMul (s : (lbPow L m).Sec) (t : (lbPow L n).Sec) (J : PUnit → L.ι) :
    powFn (secMul s t) J = powFn s J * powFn t J := by sorry

attribute [defeq] GlobalTheory.powFn_secMul
