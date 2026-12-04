-- Prove2me | Theorems.hex_ec.hex_fd.Thm_GlobalTheory_T_polyLift_one_mono_mul
-- name    : GlobalTheory.T.polyLift_one_mono_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:49:00.440167+00:00
-- url     : https://prove2.me/theorems/ecfdd74d-ad6a-5ca3-94db-36a4fb00a555
-- title:
--   T: poly Lift one mono mul
-- statement:
--   The T construction uses the poly Lift one mono mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsRadialPartPolyDiffOperatorClosedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsRadialPartPolyDiffOperatorClosedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_11.hex_86.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRadialPartPolyDiffOperatorClosed
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_6e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRadialPartPolyDiffOperatorClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polyLift_one_mono_mul : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq), PolyLift P Bs 0 0 1 ∧ (∀ o o' κ κ' a, o ≤ o' → κ ≤ κ' → PolyLift P Bs o κ a → PolyLift P Bs o' κ' a) ∧ ∀ o₁ κ₁ o₂ κ₂ a b, PolyLift P Bs o₁ κ₁ a → PolyLift P Bs o₂ κ₂ b → PolyLift P Bs (o₁ + o₂) (κ₁ + κ₂) (a * b) := by sorry
