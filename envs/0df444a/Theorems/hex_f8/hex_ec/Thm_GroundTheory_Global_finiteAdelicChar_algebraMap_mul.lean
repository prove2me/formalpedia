-- Prove2me | Theorems.hex_f8.hex_ec.Thm_GroundTheory_Global_finiteAdelicChar_algebraMap_mul
-- name    : GroundTheory.Global.finiteAdelicChar_algebraMap_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:52:26.94731+00:00
-- url     : https://prove2.me/theorems/f8ecc9f9-d582-56c4-ab4a-d2d32ec03c91
-- title:
--   Global: finite Adelic Char algebra Map mul
-- statement:
--   The Global construction uses the finite Adelic Char algebra Map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L79-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L79-L93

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

theorem GroundTheory.Global.finiteAdelicChar_algebraMap_mul (ξ η : K) :
    (finiteAdelicChar K (algebraMap K 𝔸ᶠ[K] ξ * algebraMap K 𝔸ᶠ[K] η) : ℂ) =
      𝐞 (mixedTraceForm K (mixedEmbedding K ξ) (mixedEmbedding K η)) := by sorry
