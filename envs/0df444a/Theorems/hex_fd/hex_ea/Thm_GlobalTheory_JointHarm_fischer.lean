-- Prove2me | Theorems.hex_fd.hex_ea.Thm_GlobalTheory_JointHarm_fischer
-- name    : GlobalTheory.JointHarm.fischer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:56.776629+00:00
-- url     : https://prove2.me/theorems/fdeabc30-85f2-5b56-98ce-3d3b198c7ebe
-- title:
--   Joint Harm: fischer
-- statement:
--   The Joint Harm construction uses the fischer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L218-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L218-L242

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}

theorem GlobalTheory.JointHarm.fischer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Pol p q r s →ₗ[ℂ] H} (hι : IsFockIP ι) (hinj : Function.Injective ι)
    (S : Set (Matrix (Ln p q r s) (Ln p q r s) ℂ)) (hS : ∀ M ∈ S, Odd' M)
    (hS' : ∀ M ∈ S, ∃ N ∈ S, M = N.conjTranspose) (d : ℕ) (K R : Set (Pol p q r s))
    (hK : ∀ P, (∀ M ∈ S, minusPart (omAct p q r s M) P = 0) → P ∈ K)
    (hR : ∀ P, P ∈ R ↔ ∃ Q ∈ homog (Ln p q r s) d, ∃ M ∈ S, P = plusPart (omAct p q r s M) Q) :
    homog (Ln p q r s) (d + 2) =
      (homog (Ln p q r s) (d + 2) ⊓ Submodule.span ℂ K) ⊔ Submodule.span ℂ R := by sorry
