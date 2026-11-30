-- Prove2me | Theorems.hex_e5.hex_e8.Thm_GlobalTheory_FockTensor_inner_pi_left
-- name    : GlobalTheory.FockTensor.inner_pi_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:56:06.166732+00:00
-- url     : https://prove2.me/theorems/e5e80d5a-33df-5bdd-a5b1-116519cad607
-- title:
--   Fock Tensor: inner pi left
-- statement:
--   The Fock Tensor construction uses the inner pi left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SameBlockOfPosC.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SameBlockOfPosC.lean#L141-L148

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockTensor
open Formalism.BasicNotions.TH Matrix

theorem GlobalTheory.FockTensor.inner_pi_left {p q : ℕ} {T : GrpData p q} (πU : URep T) (g : T.G) (x y : πU.H) :
    inner ℂ (πU.π g x) y = inner ℂ x (πU.π g⁻¹ y) := by sorry
