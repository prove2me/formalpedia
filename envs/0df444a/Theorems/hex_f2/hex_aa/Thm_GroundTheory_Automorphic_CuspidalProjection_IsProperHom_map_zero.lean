-- Prove2me | Theorems.hex_f2.hex_aa.Thm_GroundTheory_Automorphic_CuspidalProjection_IsProperHom_map_zero
-- name    : GroundTheory.Automorphic.CuspidalProjection.IsProperHom.map_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:31.68708+00:00
-- url     : https://prove2.me/theorems/f2aa914f-2850-4658-a0e1-f96d3f45f5be
-- title:
--   Is Proper Hom: map zero
-- statement:
--   The Is Proper Hom construction uses the map zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Unfold.lean#L30-L33

import Mathlib
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  {u : B → G}
open GroundTheory.Automorphic.CuspidalProjection.IsProperHom
variable (hu : IsProperHom u)
include hu

theorem GroundTheory.Automorphic.CuspidalProjection.IsProperHom.map_zero : u 0 = 1 := by sorry
