-- Prove2me | Theorems.hex_ed.hex_82.Thm_GlobalTheory_CompactHarm_fock_action_left_block
-- name    : GlobalTheory.CompactHarm.fock_action_left_block
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:48.00946+00:00
-- url     : https://prove2.me/theorems/ed82b0a4-7e54-5261-95f8-7f8f8ca33d4a
-- title:
--   Compact Harm: fock action left block
-- statement:
--   The Compact Harm construction uses the fock action left block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L48-L58

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm
open GlobalTheory GlobalTheory.CompactHarm
variable {m k l : ℕ}

theorem GlobalTheory.CompactHarm.fock_action_left_block (c c' : Fin k) (P : Pol m 0 k l) :
    fockAct2 m 0 k l (Eab (.inl c) (.inl c')) P = rowOp ℂ (zVar m k l) c c' P +
      (if c = c' then ((cPair m 0 : ℚ) : ℂ) else 0) • P := by sorry
