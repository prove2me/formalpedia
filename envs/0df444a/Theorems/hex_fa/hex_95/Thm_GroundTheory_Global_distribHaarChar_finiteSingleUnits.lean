-- Prove2me | Theorems.hex_fa.hex_95.Thm_GroundTheory_Global_distribHaarChar_finiteSingleUnits
-- name    : GroundTheory.Global.distribHaarChar_finiteSingleUnits
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:14:19.134599+00:00
-- url     : https://prove2.me/theorems/fa950997-2f14-4119-8254-72165776a0bd
-- title:
--   Global: distrib Haar Char finite Single Units
-- statement:
--   The Global construction uses the distrib Haar Char finite Single Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/FiniteAdeleScaling.lean#L293-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/FiniteAdeleScaling.lean#L293-L322

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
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
open NumberField IsDedekindDomain MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.distribHaarChar_finiteSingleUnits (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K)ˣ) :
    distribHaarChar 𝔸ᶠ[K] (finiteSingleUnits v z) = ‖(z : v.adicCompletion K)‖₊ := by sorry
