-- Prove2me | Theorems.hex_de.hex_ca.Thm_GlobalTheory_T_integral_fiber_decomposition_invariant
-- name    : GlobalTheory.T.integral_fiber_decomposition_invariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:38.134516+00:00
-- url     : https://prove2.me/theorems/decaa26f-99b4-57f0-a449-c01f160c50cb
-- title:
--   T: integral fiber decomposition invariant
-- statement:
--   The T construction uses the integral fiber decomposition invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralFiberDecompositionInvariantStatement.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralFiberDecompositionInvariantStatement.lean#L9-L19

import Mathlib
import Definitions.hex_4f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariant
import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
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

theorem GlobalTheory.T.integral_fiber_decomposition_invariant : ∀ {H X : Type} [MeasurableSpace H] [MeasurableSpace X] (ν : Measure H) [SFinite ν]
  (act : H → X → X), Measurable (fun p : H × X => act p.1 p.2) →
  ∀ (r : H → H → H), (∀ h₀, MeasurePreserving (r h₀) ν ν) →
  (∀ h₀ h x, act (r h₀ h) x = act h (act h₀ x)) →
  ∀ (D Z : ℕ → Set X), (∀ i, MeasurableSet (D i)) → (∀ i, MeasurableSet (Z i)) →
  (∀ i h x, act h x ∈ Z i ↔ x ∈ Z i) → (∀ x, ∃ i, x ∈ Z i) →
  (∀ i x, ν {h | act h x ∈ D i} ≠ ⊤) → (∀ i x, x ∈ Z i → ν {h | act h x ∈ D i} ≠ 0) →
  ∀ S : Set (X → X), (∀ s ∈ S, ∀ i x, s x ∈ D i ↔ x ∈ D i) → (∀ s ∈ S, ∀ i x, s x ∈ Z i ↔ x ∈ Z i) →
  (∀ s ∈ S, ∀ h, ∃ s' ∈ S, ∀ x, act h (s x) = s' (act h x)) →
  ∃ ρ : X → ℝ≥0∞, Measurable ρ ∧ (∀ x, ∫⁻ h, ρ (act h x) ∂ν = 1) ∧ ∀ s ∈ S, ∀ x, ρ (s x) = ρ x := by sorry
