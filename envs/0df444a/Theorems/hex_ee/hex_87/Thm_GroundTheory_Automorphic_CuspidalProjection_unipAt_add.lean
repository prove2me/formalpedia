-- Prove2me | Theorems.hex_ee.hex_87.Thm_GroundTheory_Automorphic_CuspidalProjection_unipAt_add
-- name    : GroundTheory.Automorphic.CuspidalProjection.unipAt_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:17:45.373855+00:00
-- url     : https://prove2.me/theorems/ee871148-c239-5241-8635-a2e56ee71c40
-- title:
--   Cuspidal Projection: unip At add
-- statement:
--   The Cuspidal Projection construction uses the unip At add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/ContinuousFiniteAdeleSingleAdd.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/ContinuousFiniteAdeleSingleAdd.lean#L87-L92

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Automorphic.CuspidalProjection.unipAt_add (y y' : UPos n r → v.adicCompletion K) :
    unipAt n r v (y + y') = unipAt n r v y * unipAt n r v y' := by sorry
