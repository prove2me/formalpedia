-- Prove2me | Theorems.hex_fe.hex_27.Thm_GlobalTheory_FinTF_lift_add
-- name    : GlobalTheory.FinTF.lift_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:16:02.358258+00:00
-- url     : https://prove2.me/theorems/fe279e82-2c6e-5414-9223-96b617a8481b
-- title:
--   Fin TF: lift add
-- statement:
--   The Fin TF construction uses the lift add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L136-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L136-L145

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

theorem GlobalTheory.FinTF.lift_add {Γ K : Subgroup G} (ξ : Representation ℂ Γ W)
    (hQ : Finite (DoubleCoset.Quotient (Γ : Set G) (K : Set G)))
    (hloc : ∀ x : G, Finite (GlobalTheory.LKLoc.locPart Γ K x))
    (v v' : DoubleCoset.Quotient (Γ : Set G) (K : Set G) → W) :
    lift Γ K ξ (v + v') = lift Γ K ξ v + lift Γ K ξ v' := by sorry
