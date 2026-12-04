-- Prove2me | Theorems.hex_fb.hex_3f.Thm_GlobalTheory_T_compact_conj_twisted_centralizer
-- name    : GlobalTheory.T.compact_conj_twisted_centralizer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:20:51.971638+00:00
-- url     : https://prove2.me/theorems/fb3fd3e9-6ce3-5c9c-981f-65f144bb1595
-- title:
--   T: compact conj twisted centralizer
-- statement:
--   The T construction uses the compact conj twisted centralizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactConjTwistedCentralizerStatement.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactConjTwistedCentralizerStatement.lean#L10-L18

import Mathlib
import Definitions.hex_44.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizer
import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
import Definitions.hex_a7.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_conj_twisted_centralizer : ∀ (n : ℕ) [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)] (d : GL (Fin n) ℂ)
  (μd : Measure (twCent (thC n) d)) [μd.IsHaarMeasure] (W₁ W₂ : Submodule ℂ (Fin n → ℂ)), W₁ ≤ W₂ →
  (∀ a ∈ twCent (thC n) d, ∀ b ∈ twCent (thC n) d, a * b = b * a) →
  (∀ t ∈ twCent (thC n) d, ∀ X ∈ nilrad W₁ W₂, t.val * X * (t⁻¹ : GL (Fin n) ℂ).val ∈ nilrad W₁ W₂) →
  (∀ C : Set (GL (Fin n) ℂ), IsCompact C → ∀ g : GL (Fin n) ℂ,
    μd {t : twCent (thC n) d | (t : GL (Fin n) ℂ) * g ∈ nSet W₁ W₂ C} ≠ ⊤) →
  ∃ ρ : GL (Fin n) ℂ → ℝ≥0∞, IsQuotNormaliser (twCent (thC n) d) μd ρ ∧
    ∀ (X : nilrad W₁ W₂) (g : GL (Fin n) ℂ), ρ (uOf X * g) = ρ g := by sorry
