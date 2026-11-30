-- Prove2me | Theorems.hex_e8.hex_30.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_closed_sdiff
-- name    : LateralTheory.DivDb.UnitFactorizationTheorem.closed_sdiff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:12:43.393157+00:00
-- url     : https://prove2.me/theorems/e830903d-0510-5c4e-a1c1-cd0663be044c
-- title:
--   Unit Factorization Theorem: closed sdiff
-- statement:
--   The Unit Factorization Theorem construction uses the closed sdiff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L173-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L173-L174

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N}

theorem LateralTheory.DivDb.UnitFactorizationTheorem.closed_sdiff {T T' : Finset (Fin n)} (h : Closed E T) (h' : Closed E T') : Closed E (T \ T') := by sorry
