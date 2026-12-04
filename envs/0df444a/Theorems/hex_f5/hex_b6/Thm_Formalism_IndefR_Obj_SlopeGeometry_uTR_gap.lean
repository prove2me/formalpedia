-- Prove2me | Theorems.hex_f5.hex_b6.Thm_Formalism_IndefR_Obj_SlopeGeometry_uTR_gap
-- name    : Formalism.IndefR.Obj.SlopeGeometry.uTR_gap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:47.153407+00:00
-- url     : https://prove2.me/theorems/f5b6a0aa-69f7-53a0-9415-039627f8bd77
-- title:
--   Slope Geometry: u TR gap
-- statement:
--   The Slope Geometry construction uses the u TR gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LiftDataTimeEqWeightTime.lean#L274-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LiftDataTimeEqWeightTime.lean#L274-L289

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_23.hex_51.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LiftDataTimeEqWeightTime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Obj Formalism.IndefR.Obj.SlopeGeometry
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef.Tree Formalism.IndefR.Links IxMeans IxMeans.MeansTie IxMeans.MeansTie2
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (conjEmb)
variable (D : D7) (P : SlopeBoundParameters) (i : Fin D.R.m)

theorem Formalism.IndefR.Obj.SlopeGeometry.uTR_gap (τ : D.what₂.Tau) (k : ℕ) (h : k + 1 < D.R.r) :
    uTR D P i τ ⟨k, by omega⟩ - uTR D P i τ ⟨k + 1, h⟩ =
      uMinus D.R.r (pp D i) (c0n D i) (uR D i τ) ⟨k, by omega⟩ - uMinus D.R.r (pp D i) (c0n D i) (uR D i τ) ⟨k + 1, h⟩ := by sorry
