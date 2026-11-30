-- Prove2me | Theorems.hex_fe.hex_1f.Thm_GroundTheory_Global_isCompact_idealFiniteAdeles
-- name    : GroundTheory.Global.isCompact_idealFiniteAdeles
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:06:58.78682+00:00
-- url     : https://prove2.me/theorems/fe1f034c-ae09-5ddb-be52-634d6d5395ec
-- title:
--   Global: is Compact ideal Finite Adeles
-- statement:
--   The Global construction uses the is Compact ideal Finite Adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L19-L22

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

theorem GroundTheory.Global.isCompact_idealFiniteAdeles (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsCompact (idealFiniteAdeles I : Set 𝔸ᶠ[K]) := by sorry
