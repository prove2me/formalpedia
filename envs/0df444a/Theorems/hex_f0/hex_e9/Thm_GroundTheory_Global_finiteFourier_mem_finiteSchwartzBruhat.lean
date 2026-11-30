-- Prove2me | Theorems.hex_f0.hex_e9.Thm_GroundTheory_Global_finiteFourier_mem_finiteSchwartzBruhat
-- name    : GroundTheory.Global.finiteFourier_mem_finiteSchwartzBruhat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:24:39.585047+00:00
-- url     : https://prove2.me/theorems/f0e9c2b4-d9a3-443e-bbca-c409844070d6
-- title:
--   Global: finite Fourier mem finite Schwartz Bruhat
-- statement:
--   The Global construction uses the finite Fourier mem finite Schwartz Bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L313-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L313-L335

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

theorem GroundTheory.Global.finiteFourier_mem_finiteSchwartzBruhat {f : 𝔸ᶠ[K] → ℂ}
    (hf : f ∈ finiteSchwartzBruhat K) : finiteFourier K f ∈ finiteSchwartzBruhat K := by sorry
