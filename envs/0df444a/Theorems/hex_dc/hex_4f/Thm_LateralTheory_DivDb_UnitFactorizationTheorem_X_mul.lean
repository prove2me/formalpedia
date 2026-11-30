-- Prove2me | Theorems.hex_dc.hex_4f.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_X_mul
-- name    : LateralTheory.DivDb.UnitFactorizationTheorem.X_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:06:23.226768+00:00
-- url     : https://prove2.me/theorems/dc4f33be-4c2f-53a8-b1e6-d1e5c18074a3
-- title:
--   Unit Factorization Theorem: X mul
-- statement:
--   The Unit Factorization Theorem construction uses the X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L200-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L200-L215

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
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}

theorem LateralTheory.DivDb.UnitFactorizationTheorem.X_mul (hp : Sys p) (hE : MUnits A p E) (M M' : Matrix {j // j ∈ Bk E r} {j // j ∈ Bk E r} C) :
    X E r (M * M') = X E r M * X E r M' := by sorry
