-- Prove2me | Theorems.hex_de.hex_7f.Thm_Formalism_MainNotions_sizeConstantAtParamsWeight_LocF_eVT_eq
-- name    : Formalism.MainNotions.sizeConstantAtParamsWeight.LocF.eVT_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:24:42.469331+00:00
-- url     : https://prove2.me/theorems/de7f421c-0c37-4fa0-be66-e99c54f5bf0a
-- title:
--   Loc F: e VT eq
-- statement:
--   The Loc F construction uses the e VT eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FlipOneTwo.lean#L206-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FlipOneTwo.lean#L206-L207

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7e.hex_dc.Def_Formalism_SharpRestriction_Divisibility_HeightShare
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_f7.hex_a6.Def_Formalism_SharpRestriction_Divisibility_ProductFirstParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.sizeConstantAtParamsWeight
open Formalism.BasicNotions NumberField Finset
variable (D : D7) (L : SizeData₂ D) (V : DivX D) (P : DIV.Align.PrinLev V) (Lc : placeRankTwoOne.Loc D V) (B : WeightFamilies.Prov D) (X : Loc D V Lc)

theorem Formalism.MainNotions.sizeConstantAtParamsWeight.LocF.eVT_eq {eps : ℝ} {Fm : Formalism.MainNotions.FamP eps} (Y : LocF Fm) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) :
    Y.eVT x i = (Y.lo x hx i).eV := by sorry
