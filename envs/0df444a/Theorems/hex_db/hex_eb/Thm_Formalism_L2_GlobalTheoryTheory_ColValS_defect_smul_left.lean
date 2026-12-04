-- Prove2me | Theorems.hex_db.hex_eb.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_defect_smul_left
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.defect_smul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:21:03.50036+00:00
-- url     : https://prove2.me/theorems/dbeb2a42-7417-5f47-bea3-8bdc3c39e788
-- title:
--   Col Val S: defect smul left
-- statement:
--   The Col Val S construction uses the defect smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L80-L86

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

theorem Formalism.L2.GlobalTheoryTheory.ColValS.defect_smul_left (t : E) (x y : Fin n → E) :
    defect φ Y G (t • x) y = starRingEnd ℂ (φ t) * defect φ Y G x y := by sorry
