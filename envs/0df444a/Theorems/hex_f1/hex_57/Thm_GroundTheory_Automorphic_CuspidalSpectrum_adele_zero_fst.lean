-- Prove2me | Theorems.hex_f1.hex_57.Thm_GroundTheory_Automorphic_CuspidalSpectrum_adele_zero_fst
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.adele_zero_fst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:12.152721+00:00
-- url     : https://prove2.me/theorems/f1572b81-137e-5fd2-a498-e64b08bb11b8
-- title:
--   Cuspidal Spectrum: adele zero fst
-- statement:
--   The Cuspidal Spectrum construction uses the adele zero fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L93-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L93-L93

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.adele_zero_fst : (0 : 𝔸[K]).1 = 0 := by sorry
