-- Prove2me | Theorems.hex_f1.hex_59.Thm_P2M_GlobalTheory_Frames_ChgOf_scal_mul__7ddbdceead04
-- name    : P2M_GlobalTheory_Frames_ChgOf_scal_mul__7ddbdceead04
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T00:05:38.728881+00:00
-- url     : https://prove2.me/theorems/f1597102-9e6a-4381-ba19-16ea0c17f482
-- title:
--   P2 M Global Theory Frames Chg Of scal mul  7ddbdceead04: P2 M Global Theory Frames Chg Of scal mul  7ddbdceead04
-- statement:
--   The P2 M Global Theory Frames Chg Of scal mul  7ddbdceead04 construction uses the P2 M Global Theory Frames Chg Of scal mul  7ddbdceead04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FrameChangeExistsUniqueOfSamePoint.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FrameChangeExistsUniqueOfSamePoint.lean#L15-L17

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroupStatement
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory GlobalTheory.Frames GlobalTheory.Frames.ChgOf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}

theorem P2M_GlobalTheory_Frames_ChgOf_scal_mul__7ddbdceead04 {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X) (a b : S) (i : (PPx x).ι) :
    scal x (a * b) i = scal x a i * scal x b i := by sorry

alias «GlobalTheory».«Frames».«ChgOf».«scal_mul'» := P2M_GlobalTheory_Frames_ChgOf_scal_mul__7ddbdceead04
