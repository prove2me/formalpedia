-- Prove2me | Theorems.hex_e6.hex_50.Thm_GlobalTheory_OrbFinAf_iotaF_tmul
-- name    : GlobalTheory.OrbFinAf.iotaF_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:07:15.762702+00:00
-- url     : https://prove2.me/theorems/e6502f24-cf2e-5b82-8c54-b4a35d4a1fbe
-- title:
--   Orb Fin Af: iota F tmul
-- statement:
--   The Orb Fin Af construction uses the iota F tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntVZero.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntVZero.lean#L16-L17

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.OrbFinAf.iotaF_tmul (G : HTGroup p) (v : AwayP p) (a : Qv v) (x : G.F) :
    iotaF G v (a ⊗ₜ[ℚ] x) = a ⊗ₜ[ℚ] algebraMap G.F G.C x := by sorry
