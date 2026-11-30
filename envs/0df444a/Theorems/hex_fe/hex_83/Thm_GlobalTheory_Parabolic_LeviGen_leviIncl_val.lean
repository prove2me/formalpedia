-- Prove2me | Theorems.hex_fe.hex_83.Thm_GlobalTheory_Parabolic_LeviGen_leviIncl_val
-- name    : GlobalTheory.Parabolic.LeviGen.leviIncl_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:07:08.487154+00:00
-- url     : https://prove2.me/theorems/fe833f08-4775-5120-8ff6-61f566dbd91c
-- title:
--   Levi Gen: levi Incl val
-- statement:
--   The Levi Gen construction uses the levi Incl val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviGeneratedCommutingBlockGL.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviGeneratedCommutingBlockGL.lean#L47-L49

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_68.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviGeneratedCommutingBlockGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Parabolic GlobalTheory.Parabolic.LeviGen
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism Matrix
variable {F : Type} [Field F] {r d d' : ℕ}

theorem GlobalTheory.Parabolic.LeviGen.leviIncl_val (b : Fin r → ℕ) (c : ℕ) (h : (block b c).card = d) (g : GL (Fin d) F) :
    ((leviIncl F b c h g : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) =
      extendMat (blockEnum b c h) (g : Matrix (Fin d) (Fin d) F) := by sorry
