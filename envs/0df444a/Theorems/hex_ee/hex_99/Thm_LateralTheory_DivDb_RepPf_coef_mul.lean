-- Prove2me | Theorems.hex_ee.hex_99.Thm_LateralTheory_DivDb_RepPf_coef_mul
-- name    : LateralTheory.DivDb.RepPf.coef_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:48:58.197378+00:00
-- url     : https://prove2.me/theorems/ee999393-8828-5ea9-9d02-b9b9302b71f3
-- title:
--   Rep Pf: coef mul
-- statement:
--   The Rep Pf construction uses the coef mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L57-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L57-L78

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable (p : Fin n → Mat C N) (E : Fin n → Fin n → Mat C N)
variable {p E}

theorem LateralTheory.DivDb.RepPf.coef_mul {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) {a b : Mat C N}
    (ha : a ∈ R) (hb : b ∈ R) (i k : Fin n) :
    coef p E (a * b) i k = ∑ j, coef p E a i j * coef p E b j k := by sorry
