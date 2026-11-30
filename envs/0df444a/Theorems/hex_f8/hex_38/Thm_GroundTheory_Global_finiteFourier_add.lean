-- Prove2me | Theorems.hex_f8.hex_38.Thm_GroundTheory_Global_finiteFourier_add
-- name    : GroundTheory.Global.finiteFourier_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:08:03.90541+00:00
-- url     : https://prove2.me/theorems/f8387e95-cd60-4737-8d3b-7ffb5de4f4fe
-- title:
--   Global: finite Fourier add
-- statement:
--   The Global construction uses the finite Fourier add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L201-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L201-L206

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.finiteFourier_add {f g : 𝔸ᶠ[K] → ℂ} (hf : Integrable f (finiteAdeleMeasure K))
    (hg : Integrable g (finiteAdeleMeasure K)) :
    finiteFourier K (f + g) = finiteFourier K f + finiteFourier K g := by sorry
