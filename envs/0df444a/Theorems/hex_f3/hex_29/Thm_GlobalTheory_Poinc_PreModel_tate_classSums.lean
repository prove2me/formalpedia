-- Prove2me | Theorems.hex_f3.hex_29.Thm_GlobalTheory_Poinc_PreModel_tate_classSums
-- name    : GlobalTheory.Poinc.PreModel.tate_classSums
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:51.150388+00:00
-- url     : https://prove2.me/theorems/f329bb7d-d1ef-5322-a5d7-72bfff87a4f5
-- title:
--   Pre Model: tate class Sums
-- statement:
--   The Pre Model construction uses the tate class Sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsUnitTermZero.lean#L129-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsUnitTermZero.lean#L129-L167

import Mathlib
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateNontrivial
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsUnitTermZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing GlobalTheory.PolFan GlobalTheory.LocM
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.PreModel
open TateSys

theorem GlobalTheory.Poinc.PreModel.tate_classSums (N₁ : ℕ) (hN : 1 ≤ N₁) : VSys.tate.pre.ClassSums N₁ := by sorry
