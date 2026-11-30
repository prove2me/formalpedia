-- Prove2me | Theorems.hex_f7.hex_aa.Thm_GlobalTheory_JointHarm_exists_orth
-- name    : GlobalTheory.JointHarm.exists_orth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:26:21.742994+00:00
-- url     : https://prove2.me/theorems/f7aa2aad-56ee-472a-8c11-1cacce20916c
-- title:
--   Joint Harm: exists orth
-- statement:
--   The Joint Harm construction uses the exists orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineKroneckerRightMatrixConjTranspose.lean#L78-L84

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

theorem GlobalTheory.JointHarm.exists_orth {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ι : V →ₗ[ℂ] H) (R : Submodule ℂ V) [FiniteDimensional ℂ R] (w : V) :
    ∃ u ∈ R, ∀ v ∈ R, inner ℂ (ι v) (ι (w - u)) = 0 := by sorry
