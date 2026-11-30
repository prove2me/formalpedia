-- Prove2me | Theorems.hex_e8.hex_9b.Thm_GlobalTheory_CuspDecay_decay_of_decay_of_growth
-- name    : GlobalTheory.CuspDecay.decay_of_decay_of_growth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:36:03.959225+00:00
-- url     : https://prove2.me/theorems/e89b717b-3c5a-5120-8eb0-212ff0fc6417
-- title:
--   Cusp Decay: decay of decay of growth
-- statement:
--   The Cusp Decay construction uses the decay of decay of growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsQuotHeightMulExpInfLe.lean#L54-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsQuotHeightMulExpInfLe.lean#L54-L91

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_56.hex_45.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsQuotHeightMulExpInfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies MeasureTheory
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspDecay
open GlobalTheory.SmoothForms

theorem GlobalTheory.CuspDecay.decay_of_decay_of_growth {G : Type} [Group G] {q : G → ℝ} (hq : ∀ g, 1 ≤ q g) {a : ℝ → G} (a0 : a 0 = 1)
    (ha : ∀ s t, a (s + t) = a s * a t) {c : ℝ} (hc : ∀ g, ∀ t ∈ Set.Icc (-1 : ℝ) 1, q (g * a t) ≤ c * q g)
    {ψ ψ₁ ψ₂ : G → ℂ} (h₁ : ∀ g, HasDerivAt (fun t => ψ (g * a t)) (ψ₁ g) 0)
    (h₂ : ∀ g, HasDerivAt (fun t => ψ₁ (g * a t)) (ψ₂ g) 0)
    (hψ : ∀ M : ℕ, ∃ C : ℝ, ∀ g, ‖ψ g‖ * q g ^ M ≤ C) {N : ℕ} {B : ℝ} (hB : ∀ g, ‖ψ₂ g‖ ≤ B * q g ^ N) (M : ℕ) :
    ∃ C : ℝ, ∀ g, ‖ψ₁ g‖ * q g ^ M ≤ C := by sorry
