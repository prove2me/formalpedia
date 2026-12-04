-- Prove2me | Theorems.hex_dd.hex_60.Thm_GroundTheory_Automorphic_CuspidalProjection_continuous_unipCoord
-- name    : GroundTheory.Automorphic.CuspidalProjection.continuous_unipCoord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:46.452074+00:00
-- url     : https://prove2.me/theorems/dd607f62-d2bd-56a9-ad67-c2122f59c48e
-- title:
--   Cuspidal Projection: continuous unip Coord
-- statement:
--   The Cuspidal Projection construction uses the continuous unip Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/ContinuousFiniteAdeleSingleAdd.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/ContinuousFiniteAdeleSingleAdd.lean#L111-L116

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

theorem GroundTheory.Automorphic.CuspidalProjection.continuous_unipCoord : Continuous (unipCoord (K := K) (n := n) (r := r) v) := by sorry
