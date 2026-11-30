-- Prove2me | Theorems.hex_de.hex_cb.Thm_GlobalTheory_ColComplete_cols_complete
-- name    : GlobalTheory.ColComplete.cols_complete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:54:37.038515+00:00
-- url     : https://prove2.me/theorems/decb53dd-0361-44c4-8467-840d431edeaf
-- title:
--   Col Complete: cols complete
-- statement:
--   The Col Complete construction uses the cols complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColsComplete.lean#L69-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColsComplete.lean#L69-L94

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColsComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.ColComplete

theorem GlobalTheory.ColComplete.cols_complete : ∀ (C : Type) [Field C] (N : ℕ) (β : Matrix (Fin N) (Fin N) C),
    β.rank ≤ N ∧ ∃ k k' : Fin N → Fin N,
      (Matrix.of fun i : Fin N => if (i : ℕ) < β.rank then β *ᵥ Pi.single (k i) 1
        else Pi.single (k' i) 1).det ≠ 0 := by sorry
