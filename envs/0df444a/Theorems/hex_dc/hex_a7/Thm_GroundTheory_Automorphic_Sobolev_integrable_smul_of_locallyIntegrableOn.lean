-- Prove2me | Theorems.hex_dc.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_integrable_smul_of_locallyIntegrableOn
-- name    : GroundTheory.Automorphic.Sobolev.integrable_smul_of_locallyIntegrableOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:50:30.608719+00:00
-- url     : https://prove2.me/theorems/dca7174b-525b-5398-bc7c-95c54c8acd70
-- title:
--   Sobolev: integrable smul of locally Integrable On
-- statement:
--   The Sobolev construction uses the integrable smul of locally Integrable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSolutions.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSolutions.lean#L23-L35

import Mathlib
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Definitions.hex_32.hex_b8.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSolutions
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
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.integrable_smul_of_locallyIntegrableOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u : E → ℂ} (hu : LocallyIntegrableOn u Ω) {φ : 𝓢(E, ℂ)} (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) : Integrable (fun x ↦ φ x • u x) := by sorry
