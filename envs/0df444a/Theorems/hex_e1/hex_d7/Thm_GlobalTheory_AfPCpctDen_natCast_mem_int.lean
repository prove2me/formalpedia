-- Prove2me | Theorems.hex_e1.hex_d7.Thm_GlobalTheory_AfPCpctDen_natCast_mem_int
-- name    : GlobalTheory.AfPCpctDen.natCast_mem_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:04.701173+00:00
-- url     : https://prove2.me/theorems/e1d742b6-f5b1-51e8-9925-b614a7f1e637
-- title:
--   Af PCpct Den: nat Cast mem int
-- statement:
--   The Af PCpct Den construction uses the nat Cast mem int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonPosDenominatorOfIsCompactFiniteAdele.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonPosDenominatorOfIsCompactFiniteAdele.lean#L15-L17

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_e4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPosDenominatorOfIsCompactFiniteAdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GlobalTheory.LKTrip GlobalTheory.LKMid
open scoped TensorProduct Classical RestrictedProduct
open GlobalTheory GlobalTheory.AfPCpctDen

theorem GlobalTheory.AfPCpctDen.natCast_mem_int (v : HeightOneSpectrum ℤ) (n : ℕ) :
    (n : v.adicCompletion ℚ) ∈ v.adicCompletionIntegers ℚ := by sorry
