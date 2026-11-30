-- Prove2me | Theorems.hex_f5.hex_4f.Thm_GlobalTheory_SeqCx_hbd_single
-- name    : GlobalTheory.SeqCx.hbd_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:43:11.095434+00:00
-- url     : https://prove2.me/theorems/f54f886d-9641-5225-b06c-8c6e5e1f16dc
-- title:
--   Seq Cx: hbd single
-- statement:
--   The Seq Cx construction uses the hbd single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqBoundariesLowerBidegreeOfSubClosed.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqBoundariesLowerBidegreeOfSubClosed.lean#L19-L23

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_15.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqBoundariesLowerBidegreeOfSubClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeqCx
open Finsupp

theorem GlobalTheory.SeqCx.hbd_single (V W : Type) (z : List V × List W) :
    hbd V W (Finsupp.single z 1) =
      ∑ i ∈ Finset.range z.1.length, (-1 : ℤ) ^ i • Finsupp.single (z.1.eraseIdx i, z.2) (1 : ℤ) := by sorry
