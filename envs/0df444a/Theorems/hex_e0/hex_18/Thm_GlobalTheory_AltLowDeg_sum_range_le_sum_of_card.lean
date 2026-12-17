-- Prove2me | Theorems.hex_e0.hex_18.Thm_GlobalTheory_AltLowDeg_sum_range_le_sum_of_card
-- name    : GlobalTheory.AltLowDeg.sum_range_le_sum_of_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:14:48.123996+00:00
-- url     : https://prove2.me/theorems/e01813dd-16f2-5955-a970-df342aef83cb
-- title:
--   Alt Low Deg: sum range le sum of card
-- statement:
--   The Alt Low Deg construction uses the sum range le sum of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingFunctionalLowDegree.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingFunctionalLowDegree.lean#L8-L25

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegree
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.AltLowDeg

theorem GlobalTheory.AltLowDeg.sum_range_le_sum_of_card (n : ℕ) : ∀ S : Finset ℕ, S.card = n → ∑ i ∈ Finset.range n, i ≤ ∑ s ∈ S, s := by sorry
