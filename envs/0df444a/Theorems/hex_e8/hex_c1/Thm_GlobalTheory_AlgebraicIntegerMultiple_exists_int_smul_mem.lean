-- Prove2me | Theorems.hex_e8.hex_c1.Thm_GlobalTheory_AlgebraicIntegerMultiple_exists_int_smul_mem
-- name    : GlobalTheory.AlgebraicIntegerMultiple.exists_int_smul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:39.216043+00:00
-- url     : https://prove2.me/theorems/e8c10a51-f537-48eb-95e3-c9754c75de2c
-- title:
--   Algebraic Integer Multiple: exists int smul mem
-- statement:
--   The Algebraic Integer Multiple construction uses the exists int smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgebraicInt.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgebraicInt.lean#L11-L39

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgebraicIntegerMultiple
open NumberField

theorem GlobalTheory.AlgebraicIntegerMultiple.exists_int_smul_mem {E : Type} [Field E] [NumberField E] {d : ℕ}
    {L : Submodule (RingOfIntegers E) (Fin d → E)}
    (hL : Submodule.IsLattice E L) (w : Fin d → E) :
    ∃ N : ℤ, N ≠ 0 ∧ N • w ∈ L := by sorry
