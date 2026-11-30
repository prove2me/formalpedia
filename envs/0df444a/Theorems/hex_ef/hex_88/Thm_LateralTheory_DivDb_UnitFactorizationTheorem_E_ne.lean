-- Prove2me | Theorems.hex_ef.hex_88.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_E_ne
-- name    : LateralTheory.DivDb.UnitFactorizationTheorem.E_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:06:22.477619+00:00
-- url     : https://prove2.me/theorems/ef88c5cf-28b2-51e3-a463-f1262e2fd73a
-- title:
--   Unit Factorization Theorem: E ne
-- statement:
--   The Unit Factorization Theorem construction uses the E ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L166-L167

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

theorem LateralTheory.DivDb.UnitFactorizationTheorem.E_ne (hE : MUnits A p E) {i j k : Fin n} (h1 : E i j ≠ 0) (h2 : E j k ≠ 0) : E i k ≠ 0 := by sorry
