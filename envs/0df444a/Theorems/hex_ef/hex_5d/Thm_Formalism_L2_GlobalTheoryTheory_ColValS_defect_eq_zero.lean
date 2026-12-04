-- Prove2me | Theorems.hex_ef.hex_5d.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_defect_eq_zero
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.defect_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:21:03.95054+00:00
-- url     : https://prove2.me/theorems/ef5d945f-a179-5ca4-874e-2e02a0759334
-- title:
--   Col Val S: defect eq zero
-- statement:
--   The Col Val S construction uses the defect eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L98-L114

import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_56.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
variable (φ : E →+* ℂ) (hφ : ∀ a, φ (star a) = starRingEnd ℂ (φ a)) (Y : Matrix (Fin n) (Fin n) ℂ) (G : Matrix (Fin n) (Fin n) E)
include hφ

theorem Formalism.L2.GlobalTheoryTheory.ColValS.defect_eq_zero (t : E) (ht : (φ t).im ≠ 0) (h0 : ∀ x, defect φ Y G x x = 0) (x y : Fin n → E) :
    defect φ Y G x y = 0 := by sorry
