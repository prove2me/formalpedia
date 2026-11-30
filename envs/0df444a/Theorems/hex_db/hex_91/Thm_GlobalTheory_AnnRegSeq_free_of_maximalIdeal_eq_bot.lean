-- Prove2me | Theorems.hex_db.hex_91.Thm_GlobalTheory_AnnRegSeq_free_of_maximalIdeal_eq_bot
-- name    : GlobalTheory.AnnRegSeq.free_of_maximalIdeal_eq_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:49:51.0045+00:00
-- url     : https://prove2.me/theorems/db91e790-1afd-57c8-a8d3-3e3da5fdd8f8
-- title:
--   Ann Reg Seq: free of maximal Ideal eq bot
-- statement:
--   The Ann Reg Seq construction uses the free of maximal Ideal eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnnihilatorQuotientSmulTopOfFree.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnnihilatorQuotientSmulTopOfFree.lean#L10-L14

import Mathlib
import Definitions.hex_a0.hex_46.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ExistsIsRegularAppendOfModDepthGE
import Definitions.hex_5f.hex_be.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_Bridge
import Definitions.hex_1f.hex_ea.Def_ReciprocityTheory_CommutativeAlgebra_MaximalIdealSquares_RingKrullDimQuotientSpanSingletonAddOne
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorQuotientSmulTopOfFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing RingTheory.Sequence Pointwise
open GlobalTheory GlobalTheory.AnnRegSeq

theorem GlobalTheory.AnnRegSeq.free_of_maximalIdeal_eq_bot {B M : Type} [CommRing B] [IsLocalRing B] [AddCommGroup M]
    [Module B M] (hm : maximalIdeal B = ⊥) : Module.Free B M := by sorry
