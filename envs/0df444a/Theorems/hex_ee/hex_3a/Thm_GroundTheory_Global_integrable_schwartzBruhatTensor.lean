-- Prove2me | Theorems.hex_ee.hex_3a.Thm_GroundTheory_Global_integrable_schwartzBruhatTensor
-- name    : GroundTheory.Global.integrable_schwartzBruhatTensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:44:52.272288+00:00
-- url     : https://prove2.me/theorems/ee3af9e9-d93a-59f0-b05b-128d395942a7
-- title:
--   Global: integrable schwartz Bruhat Tensor
-- statement:
--   The Global construction uses the integrable schwartz Bruhat Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhat.lean#L47-L50

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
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
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.integrable_schwartzBruhatTensor (φ : 𝓢(mixedSpace K, ℂ)) {g : 𝔸ᶠ[K] → ℂ}
    (hg : g ∈ finiteSchwartzBruhat K) :
    Integrable (schwartzBruhatTensor φ g) (adeleMeasure K) := by sorry
