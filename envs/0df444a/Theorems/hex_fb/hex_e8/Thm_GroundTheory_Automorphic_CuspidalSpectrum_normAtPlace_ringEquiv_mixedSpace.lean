-- Prove2me | Theorems.hex_fb.hex_e8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_normAtPlace_ringEquiv_mixedSpace
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.normAtPlace_ringEquiv_mixedSpace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:01:17.44545+00:00
-- url     : https://prove2.me/theorems/fbe89c0a-2995-5bcf-90b6-76c083bddb50
-- title:
--   Cuspidal Spectrum: norm At Place ring Equiv mixed Space
-- statement:
--   The Cuspidal Spectrum construction uses the norm At Place ring Equiv mixed Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L19-L28

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.normAtPlace_ringEquiv_mixedSpace (z : InfiniteAdeleRing K) (w : InfinitePlace K) :
    mixedEmbedding.normAtPlace w (InfiniteAdeleRing.ringEquiv_mixedSpace K z) = ‖z w‖ := by sorry
