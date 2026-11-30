-- Prove2me | Theorems.hex_ed.hex_f7.Thm_UpperTheory_Reformulated_B_SingleMemOfDiagonal_single_mem_of_diag
-- name    : UpperTheory.Reformulated.B.SingleMemOfDiagonal.single_mem_of_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:16:51.503135+00:00
-- url     : https://prove2.me/theorems/edf74a12-3b04-43a5-9947-a897ac48eb73
-- title:
--   Single Mem Of Diagonal: single mem of diag
-- statement:
--   The Single Mem Of Diagonal construction uses the single mem of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SingleMemOfDiagonal.lean#L3-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SingleMemOfDiagonal.lean#L3-L34

import Mathlib
import Definitions.hex_da.hex_74.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SingleMemOfDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.SingleMemOfDiagonal.single_mem_of_diag :
    ∀ {κ : Type} [inst : Field κ] {m : ℕ} (d : Fin m → κ),
    Function.Injective d →
      ∀ (W : Submodule κ (Fin m → κ)),
        (∀ v ∈ W, (Matrix.diagonal d).mulVec v ∈ W) →
          ∀ v ∈ W, ∀ (i : Fin m), v i ≠ (0 : κ) → Pi.single i (1 : κ) ∈ W := by sorry
