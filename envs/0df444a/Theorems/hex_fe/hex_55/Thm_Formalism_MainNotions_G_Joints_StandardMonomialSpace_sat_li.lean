-- Prove2me | Theorems.hex_fe.hex_55.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sat_li
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_li
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:43:09.624048+00:00
-- url     : https://prove2.me/theorems/fe554b97-b4dd-53ba-9b8a-bc3348e2c43e
-- title:
--   Standard Monomial Space: sat li
-- statement:
--   The Standard Monomial Space construction uses the sat li property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1474-L1487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1474-L1487

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.sat_li {R M ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] (v : ι → M)
    (hv : LinearIndependent R v) (s : Set ι) (f : M) (hf : f ∈ Submodule.span R (Set.range v)) (a : R) (ha : a ≠ 0)
    (haf : a • f ∈ Submodule.span R (v '' s)) : f ∈ Submodule.span R (v '' s) := by sorry
