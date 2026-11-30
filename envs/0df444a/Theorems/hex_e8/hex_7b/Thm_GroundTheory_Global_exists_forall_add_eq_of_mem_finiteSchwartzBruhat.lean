-- Prove2me | Theorems.hex_e8.hex_7b.Thm_GroundTheory_Global_exists_forall_add_eq_of_mem_finiteSchwartzBruhat
-- name    : GroundTheory.Global.exists_forall_add_eq_of_mem_finiteSchwartzBruhat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:48.061127+00:00
-- url     : https://prove2.me/theorems/e87be921-ce83-5b52-9ad6-94c3804f0cb5
-- title:
--   Global: exists forall add eq of mem finite Schwartz Bruhat
-- statement:
--   The Global construction uses the exists forall add eq of mem finite Schwartz Bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L100-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L100-L138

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

theorem GroundTheory.Global.exists_forall_add_eq_of_mem_finiteSchwartzBruhat {f : 𝔸ᶠ[K] → ℂ}
    (hf : f ∈ finiteSchwartzBruhat K) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∀ x, ∀ h ∈ idealFiniteAdeles I, f (x + h) = f x := by sorry
