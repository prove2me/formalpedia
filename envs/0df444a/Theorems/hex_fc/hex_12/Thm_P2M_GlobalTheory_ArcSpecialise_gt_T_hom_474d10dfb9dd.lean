-- Prove2me | Theorems.hex_fc.hex_12.Thm_P2M_GlobalTheory_ArcSpecialise_gt_T_hom_474d10dfb9dd
-- name    : P2M_GlobalTheory_ArcSpecialise_gt_T_hom_474d10dfb9dd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:55:57.827598+00:00
-- url     : https://prove2.me/theorems/fc12cb20-2d08-4bd3-940d-2b220ef23ea0
-- title:
--   P2 M Global Theory Arc Specialise gt T hom 474d10dfb9dd: P2 M Global Theory Arc Specialise gt T hom 474d10dfb9dd
-- statement:
--   The P2 M Global Theory Arc Specialise gt T hom 474d10dfb9dd construction uses the P2 M Global Theory Arc Specialise gt T hom 474d10dfb9dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsPullFOfGenRel.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsPullFOfGenRel.lean#L150-L152

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left}

theorem P2M_GlobalTheory_ArcSpecialise_gt_T_hom_474d10dfb9dd {T : Over (Spec (CommRingCat.of R))} (b : T ⟶ D.P.A) (χ : D.X) (i : Fin 4) :
    DegPre.gtφT D T b χ i ≫ D.P.A.hom = T.hom := by sorry

alias «GlobalTheory».«ArcSpecialise».«gtφT_hom» := P2M_GlobalTheory_ArcSpecialise_gt_T_hom_474d10dfb9dd
