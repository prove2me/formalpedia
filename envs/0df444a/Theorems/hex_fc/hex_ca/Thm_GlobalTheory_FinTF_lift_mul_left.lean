-- Prove2me | Theorems.hex_fc.hex_ca.Thm_GlobalTheory_FinTF_lift_mul_left
-- name    : GlobalTheory.FinTF.lift_mul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:16:05.855475+00:00
-- url     : https://prove2.me/theorems/fccadaa0-eb43-5577-9f2e-38bd92278c6a
-- title:
--   Fin TF: lift mul left
-- statement:
--   The Fin TF construction uses the lift mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L218-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L218-L232

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FinTF
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.FinTF.lift_mul_left {Γ K : Subgroup G} (ξ : Representation ℂ Γ W)
    (hQ : Finite (DoubleCoset.Quotient (Γ : Set G) (K : Set G)))
    (hloc : ∀ x : G, Finite (GlobalTheory.LKLoc.locPart Γ K x))
    (v : DoubleCoset.Quotient (Γ : Set G) (K : Set G) → W) (γ : Γ) (g : G) :
    lift Γ K ξ v ((γ : G) * g) = ξ γ (lift Γ K ξ v g) := by sorry
