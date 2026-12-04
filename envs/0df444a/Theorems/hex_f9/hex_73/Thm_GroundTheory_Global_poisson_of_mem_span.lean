-- Prove2me | Theorems.hex_f9.hex_73.Thm_GroundTheory_Global_poisson_of_mem_span
-- name    : GroundTheory.Global.poisson_of_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:56:33.172321+00:00
-- url     : https://prove2.me/theorems/f973bb96-bdc5-45b6-b1d8-c19f069072a9
-- title:
--   Global: poisson of mem span
-- statement:
--   The Global construction uses the poisson of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L216-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L216-L243

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.poisson_of_mem_span {F : 𝔸[K] → ℂ} (hF : F ∈ Submodule.span ℂ {F | ∃ (φ : 𝓢(mixedSpace K, ℂ))
      (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : 𝔸ᶠ[K]), F = schwartzBruhatTensor φ (cosetIndicator I b)}) :
    Summable (fun ξ : K ↦ ‖F (algebraMap K 𝔸[K] ξ)‖) ∧
      Summable (fun ξ : K ↦ ‖adelicFourier K F (algebraMap K 𝔸[K] ξ)‖) ∧
      ∑' ξ : K, F (algebraMap K 𝔸[K] ξ) = ∑' ξ : K, adelicFourier K F (algebraMap K 𝔸[K] ξ) := by sorry
