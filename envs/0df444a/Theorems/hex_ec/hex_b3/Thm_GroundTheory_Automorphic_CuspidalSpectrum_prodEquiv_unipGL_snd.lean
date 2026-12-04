-- Prove2me | Theorems.hex_ec.hex_b3.Thm_GroundTheory_Automorphic_CuspidalSpectrum_prodEquiv_unipGL_snd
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.prodEquiv_unipGL_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:07:23.497882+00:00
-- url     : https://prove2.me/theorems/ecb39475-222d-53ba-a1a9-8fb6e87e5a8e
-- title:
--   Cuspidal Spectrum: prod Equiv unip GL snd
-- statement:
--   The Cuspidal Spectrum construction uses the prod Equiv unip GL snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L109-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L109-L119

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.prodEquiv_unipGL_snd {r : ℕ} (z : UPos n r → 𝔸[K]) :
    (AdelicGLn.prodEquiv K n (unipGL z)).2 = unipGL fun p => (z p).2 := by sorry
