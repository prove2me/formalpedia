-- Prove2me | Theorems.hex_f9.hex_75.Thm_GlobalTheory_T_charpoly_la_eq_pow
-- name    : GlobalTheory.T.charpoly_la_eq_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:38:39.066147+00:00
-- url     : https://prove2.me/theorems/f9752de7-7372-5e6f-84f3-557a818ae778
-- title:
--   T: charpoly la eq pow
-- statement:
--   The T construction uses the charpoly la eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyLaEqPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyLaEqPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyLaEqPow
import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_fc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyLaEqPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.charpoly_la_eq_pow : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (c : 𝓞 D.F), haveI := D.freeLa; haveI := D.finLa; LinearMap.charpoly (DistribMulAction.toLinearMap ℤ D.La (algebraMap (𝓞 D.F) D.O c)) = (LinearMap.charpoly (LinearMap.mulLeft ℤ c)) ^ (D.m * D.n) := by sorry
