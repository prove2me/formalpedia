-- Prove2me | Theorems.hex_de.hex_f1.Thm_LateralTheory_DivDb_RepPf_bb_ne
-- name    : LateralTheory.DivDb.RepPf.bb_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:44.371586+00:00
-- url     : https://prove2.me/theorems/def16fad-d8af-5613-b64e-f0cc34dd7922
-- title:
--   Rep Pf: bb ne
-- statement:
--   The Rep Pf construction uses the bb ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L129-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L129-L130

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
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}

theorem LateralTheory.DivDb.RepPf.bb_ne {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) (j : Fin n) :
    E j (bb E j) ≠ 0 := by sorry
