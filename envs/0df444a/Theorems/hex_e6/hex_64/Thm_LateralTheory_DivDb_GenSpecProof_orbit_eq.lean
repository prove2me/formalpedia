-- Prove2me | Theorems.hex_e6.hex_64.Thm_LateralTheory_DivDb_GenSpecProof_orbit_eq
-- name    : LateralTheory.DivDb.GenSpecProof.orbit_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:00.327056+00:00
-- url     : https://prove2.me/theorems/e66494a7-ba5a-52c5-900a-d559f49527b3
-- title:
--   Gen Spec Proof: orbit eq
-- statement:
--   The Gen Spec Proof construction uses the orbit eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GenSpecProof.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/GenSpecProof.lean#L18-L30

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

theorem LateralTheory.DivDb.GenSpecProof.orbit_eq (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (univ.filter (fun m => π.SameCycle k m)) =
      (range (Function.minimalPeriod π k)).image (fun s => (π^[s]) k) := by sorry
