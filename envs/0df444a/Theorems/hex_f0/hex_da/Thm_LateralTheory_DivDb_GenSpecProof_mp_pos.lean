-- Prove2me | Theorems.hex_f0.hex_da.Thm_LateralTheory_DivDb_GenSpecProof_mp_pos
-- name    : LateralTheory.DivDb.GenSpecProof.mp_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:59.41112+00:00
-- url     : https://prove2.me/theorems/f0da8fca-dca1-44da-9a5a-c78fc8876e27
-- title:
--   Gen Spec Proof: mp pos
-- statement:
--   The Gen Spec Proof construction uses the mp pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GenSpecProof.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GenSpecProof.lean#L15-L16

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GenSpecProof
open LateralTheory.DivDb Finset
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.GenSpecProof.mp_pos (π : Equiv.Perm (Fin n)) (k : Fin n) : 0 < Function.minimalPeriod π k := by sorry
