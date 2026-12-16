-- Prove2me | Theorems.hex_fb.hex_fc.Thm_P2M_GlobalTheory_aeval_int_eq_eval__f55d335b9100
-- name    : P2M_GlobalTheory_aeval_int_eq_eval__f55d335b9100
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:04:23.906481+00:00
-- url     : https://prove2.me/theorems/fbfc0c4c-0e03-5587-9308-eec5d78b63aa
-- title:
--   P2 M Global Theory aeval int eq eval  f55d335b9100: P2 M Global Theory aeval int eq eval  f55d335b9100
-- statement:
--   The P2 M Global Theory aeval int eq eval  f55d335b9100 construction uses the P2 M Global Theory aeval int eq eval  f55d335b9100 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdAevalPadicRootsCharpolyEqDet.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdAevalPadicRootsCharpolyEqDet.lean#L7-L11

import Mathlib
import Definitions.hex_ac.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetAevalEqProdArootsCharpolyStatement
import Definitions.hex_fa.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdAevalPadicRootsCharpolyEqDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem P2M_GlobalTheory_aeval_int_eq_eval__f55d335b9100 {A : Type} [Ring A] [inst : Algebra ℤ A] (x : A) (R : ℤ[X]) :
    @aeval ℤ A _ _ inst x R = eval₂ (Int.castRingHom A) x R := by sorry

alias «GlobalTheory».«aeval_int_eq_eval₂» := P2M_GlobalTheory_aeval_int_eq_eval__f55d335b9100
