-- Prove2me | Theorems.hex_e0.hex_f0.Thm_GlobalTheory_FibreHadamard_fibre_hadamard
-- name    : GlobalTheory.FibreHadamard.fibre_hadamard
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:35.155379+00:00
-- url     : https://prove2.me/theorems/e0f026b6-9bdc-4283-a450-593ec2c4cb93
-- title:
--   Fibre Hadamard: fibre hadamard
-- statement:
--   The Fibre Hadamard construction uses the fibre hadamard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVanishingLocalProductDecomposition.lean#L13-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVanishingLocalProductDecomposition.lean#L13-L105

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplaneFactor
import Definitions.hex_2c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVanishingLocalProductDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FibreHadamard

theorem GlobalTheory.FibreHadamard.fibre_hadamard : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g m : ℕ} (B : Set E) (r : Pt E g → Ext m), IsOpen B → ContDiffOn ℝ ∞ r (cov B g) → ∀ b ∈ B, (∀ z, r (b, z) = 0) → ∀ z : Fin g → ℂ, ∃ (N : ℕ) (ψ : Fin N → E → ℂ) (q : Fin N → Pt E g → Ext m), (∀ k, ContDiff ℝ ∞ (ψ k)) ∧ (∀ k, ψ k b = 0) ∧ (∀ k, ContDiff ℝ ∞ (q k)) ∧ r =ᶠ[𝓝 (b, z)] fun Q => ∑ k, ψ k Q.1 • q k Q := by sorry
