-- Prove2me | Theorems.hex_eb.hex_78.Thm_GlobalTheory_T_powers_linearIndependent_over_localTensorCenter
-- name    : GlobalTheory.T.powers_linearIndependent_over_localTensorCenter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:21.528168+00:00
-- url     : https://prove2.me/theorems/eb7814b2-f483-5f72-85bb-8ac25e0df7cc
-- title:
--   T: powers linear Independent over local Tensor Center
-- statement:
--   The T construction uses the powers linear Independent over local Tensor Center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowersLinearIndependentOverLocalTensorCenterStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowersLinearIndependentOverLocalTensorCenterStatement.lean#L10-L11

import Mathlib
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowersLinearIndependentOverLocalTensorCenter
import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_bd.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowersLinearIndependentOverLocalTensorCenterStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.powers_linearIndependent_over_localTensorCenter : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (γ : G.C), (minpoly G.F γ).natDegree = G.n → ∀ (v : AwayP p) (c : Fin G.n → Qv v ⊗[ℚ] G.F), ∑ i, iotaF G v (c i) * (1 : Qv v) ⊗ₜ[ℚ] γ ^ (i : ℕ) = 0 → c = 0 := by sorry
