-- Prove2me | Theorems.hex_f5.hex_e4.Thm_P2M_GlobalTheory_InvRatFun_coeff_comp_X_add_C_sub__f8eb273a3f3a
-- name    : P2M_GlobalTheory_InvRatFun_coeff_comp_X_add_C_sub__f8eb273a3f3a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:43:59.018605+00:00
-- url     : https://prove2.me/theorems/f5e4f48f-aa59-5dea-8ce4-994678224b28
-- title:
--   P2 M Global Theory Inv Rat Fun coeff comp X add C sub  f8eb273a3f3a: P2 M Global Theory Inv Rat Fun coeff comp X add C sub  f8eb273a3f3a
-- statement:
--   The P2 M Global Theory Inv Rat Fun coeff comp X add C sub  f8eb273a3f3a construction uses the P2 M Global Theory Inv Rat Fun coeff comp X add C sub  f8eb273a3f3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedShiftFixedRatioConstDomain.lean#L30-L37

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_9e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedShiftFixedRatioConstDomain
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.InvRatFun
variable {F : Type} [Field F]

theorem P2M_GlobalTheory_InvRatFun_coeff_comp_X_add_C_sub__f8eb273a3f3a (P : F[X]) (r : F) (e : ℕ) (hP : P.degree ≤ (e + 1 : ℕ)) :
    (P.comp (X + C r) - P).coeff e = r * (e + 1) * P.coeff (e + 1) := by sorry

alias «GlobalTheory».«InvRatFun».«coeff_comp_X_add_C_sub'» := P2M_GlobalTheory_InvRatFun_coeff_comp_X_add_C_sub__f8eb273a3f3a
