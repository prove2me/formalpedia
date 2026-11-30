-- Prove2me | Theorems.hex_e5.hex_47.Thm_GroundTheory_Global_mem_vadd_idealFiniteAdeles
-- name    : GroundTheory.Global.mem_vadd_idealFiniteAdeles
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:09:03.834034+00:00
-- url     : https://prove2.me/theorems/e5472d21-3bef-57a1-b845-658d5f83d101
-- title:
--   Global: mem vadd ideal Finite Adeles
-- statement:
--   The Global construction uses the mem vadd ideal Finite Adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L72-L74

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

theorem GroundTheory.Global.mem_vadd_idealFiniteAdeles {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {a x : 𝔸ᶠ[K]} :
    x ∈ a +ᵥ (idealFiniteAdeles I : Set 𝔸ᶠ[K]) ↔ x - a ∈ idealFiniteAdeles I := by sorry
