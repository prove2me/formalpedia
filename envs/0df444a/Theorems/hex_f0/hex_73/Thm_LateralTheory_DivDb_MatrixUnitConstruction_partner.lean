-- Prove2me | Theorems.hex_f0.hex_73.Thm_LateralTheory_DivDb_MatrixUnitConstruction_partner
-- name    : LateralTheory.DivDb.MatrixUnitConstruction.partner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:42.90505+00:00
-- url     : https://prove2.me/theorems/f0731e8a-5d73-5b12-9ef8-691bbea5f103
-- title:
--   Matrix Unit Construction: partner
-- statement:
--   The Matrix Unit Construction construction uses the partner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MatUnitsOf.lean#L52-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MatUnitsOf.lean#L52-L93

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.MatrixUnitConstruction
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {A : Subalgebra C (Mat C N)} {p : Fin n → Mat C N}

theorem LateralTheory.DivDb.MatrixUnitConstruction.partner (hp : Sys p) (hc : Corner A p) (hA : NoNil A) {i j : Fin n} {Y : Mat C N}
    (hYA : Y ∈ A) (hYl : p i * Y = Y) (hYr : Y * p j = Y) (hY0 : Y ≠ 0) :
    ∃ w, Pr A p i j Y w := by sorry
