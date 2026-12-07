-- Prove2me | Theorems.hex_fa.hex_32.Thm_GlobalTheory_SchrIrred_eq_zero_of_schrF
-- name    : GlobalTheory.SchrIrred.eq_zero_of_schrF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:14:12.296011+00:00
-- url     : https://prove2.me/theorems/fa32db3a-d514-55f6-bc11-e1028b686215
-- title:
--   Schr Irred: eq zero of schr F
-- statement:
--   The Schr Irred construction uses the eq zero of schr F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerInvariantFunctionalZero.lean#L185-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerInvariantFunctionalZero.lean#L185-L202

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Definitions.hex_f7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeShiftedCutoffSummable
import Definitions.hex_d9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulatedSchwartzSeminormPolynomial
import Definitions.hex_41.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SchrIrred
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.SchrIrred.eq_zero_of_schrF : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (P : V → V → ℝ), GlobalTheory.ArchUniq.IsPairing P → ∀ (T : 𝓢(V, ℂ) →L[ℂ] ℂ) (g : 𝓢(V, ℂ)), g ≠ 0 → (∀ (w : V × V) (g₁ : 𝓢(V, ℂ)), ⇑g₁ = GlobalTheory.ArchUniq.schrF P w ⇑g → T g₁ = 0) → T = 0 := by sorry
