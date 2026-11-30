-- Prove2me | Theorems.hex_e3.hex_18.Thm_GlobalTheory_OrbFinAfFixed_isIntV_one_tmul_eventually
-- name    : GlobalTheory.OrbFinAfFixed.isIntV_one_tmul_eventually
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:18:48.194182+00:00
-- url     : https://prove2.me/theorems/e318a5a9-01e1-596f-8ad2-bf33622bdc5a
-- title:
--   Orb Fin Af Fixed: is Int V one tmul eventually
-- statement:
--   The Orb Fin Af Fixed construction uses the is Int V one tmul eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupActionRingHom.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupActionRingHom.lean#L23-L31

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.OrbFinAfFixed

theorem GlobalTheory.OrbFinAfFixed.isIntV_one_tmul_eventually : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (c : G.C),
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), IsIntV G v ((1 : Qv v) ⊗ₜ[ℚ] c) := by sorry
