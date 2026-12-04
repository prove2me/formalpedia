-- Prove2me | Theorems.hex_e0.hex_00.Thm_GlobalTheory_T_finrank_ksSub_map_cls_eq_finrank_homO
-- name    : GlobalTheory.T.finrank_ksSub_map_cls_eq_finrank_homO
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:10.045837+00:00
-- url     : https://prove2.me/theorems/e00051d2-dc65-5e29-9d34-893162c80e07
-- title:
--   T: finrank ks Sub map cls eq finrank hom O
-- statement:
--   The T construction uses the finrank ks Sub map cls eq finrank hom O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKsSubMapClsEqHomOStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKsSubMapClsEqHomOStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKsSubMapClsEqHomO
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_d8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKsSubMapClsEqHomOStatement
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module GlobalTheory.HTRho GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_ksSub_map_cls_eq_finrank_homO : ∀ {k O H : Type*} [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H] [Ring O] (σ : O →+* Module.End k H) (G Z : Submodule k H) (hG : ∀ a, ∀ x ∈ G, σ a x ∈ G) (hZ : ∀ a, ∀ x ∈ Z, σ a x ∈ Z), Z ≤ G → finrank k ((ksSub σ 0 G Z).map (cls G)) = finrank k (homO (qAct (rAct σ G hG) (Z.comap G.subtype) (fun a x hx => hZ a x hx)) (qAct σ G hG)) := by sorry
