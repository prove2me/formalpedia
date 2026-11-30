-- Prove2me | Theorems.hex_e0.hex_96.Thm_LateralTheory_DivDb_GradePf_lac_key
-- name    : LateralTheory.DivDb.GradePf.lac_key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:40.190653+00:00
-- url     : https://prove2.me/theorems/e096612c-344f-586b-8bc1-caa04fc0e0c3
-- title:
--   Grade Pf: lac key
-- statement:
--   The Grade Pf construction uses the lac key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GradePf.lean#L45-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GradePf.lean#L45-L77

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8e.hex_3e.Def_Development_EtaleCohomology_DivisorCycles_GradePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GradePf
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.GradePf.lac_key [CharZero C] {e : Fin n → C} (hL : IsLac e) {i j k l : Fin n} (hij : i ≠ j)
    (h : e i - e j = e k - e l) : k = i ∧ l = j := by sorry
