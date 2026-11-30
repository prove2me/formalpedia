-- Prove2me | Theorems.hex_f9.hex_b5.Thm_GroundTheory_Automorphic_Sobolev_eqOn_of_integral_smul_eq
-- name    : GroundTheory.Automorphic.Sobolev.eqOn_of_integral_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:13:44.101608+00:00
-- url     : https://prove2.me/theorems/f9b5786d-93c8-4b84-bdb7-d23b0ccdada5
-- title:
--   Sobolev: eq On of integral smul eq
-- statement:
--   The Sobolev construction uses the eq On of integral smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSmooth.lean#L21-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSmooth.lean#L21-L47

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.eqOn_of_integral_smul_eq {g h : E → ℂ} (hg : Continuous g) (hh : Continuous h) {V : Set E}
    (hV : IsOpen V) (H : ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x, φ x • g x = ∫ x, φ x • h x) : Set.EqOn g h V := by sorry
