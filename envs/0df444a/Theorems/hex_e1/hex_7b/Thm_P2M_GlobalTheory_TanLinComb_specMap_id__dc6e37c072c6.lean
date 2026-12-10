-- Prove2me | Theorems.hex_e1.hex_7b.Thm_P2M_GlobalTheory_TanLinComb_specMap_id__dc6e37c072c6
-- name    : P2M_GlobalTheory_TanLinComb_specMap_id__dc6e37c072c6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:35:28.902878+00:00
-- url     : https://prove2.me/theorems/e17be0cb-f951-5a22-961a-1dee7d819b80
-- title:
--   P2 M Global Theory Tan Lin Comb spec Map id  dc6e37c072c6: P2 M Global Theory Tan Lin Comb spec Map id  dc6e37c072c6
-- statement:
--   The P2 M Global Theory Tan Lin Comb spec Map id  dc6e37c072c6 construction uses the P2 M Global Theory Tan Lin Comb spec Map id  dc6e37c072c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorOfDualPointAdditiveLieComb.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorOfDualPointAdditiveLieComb.lean#L54-L56

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLieBasisOfHolUnif
import Definitions.hex_31.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorOfDualPointAdditiveLieComb
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.TanLinComb
variable {R : Type} [CommRing R] [IsDomain R] [Algebra (FractionRing R) ℂ]
variable {P P' P'' : Type} [CommRing P] [Algebra ℂ P] [CommRing P'] [Algebra ℂ P'] [CommRing P''] [Algebra ℂ P'']

theorem P2M_GlobalTheory_TanLinComb_specMap_id__dc6e37c072c6 : mapP (R := R) (AlgHom.id ℂ P) = 𝟙 _ := by sorry

alias «GlobalTheory».«TanLinComb».«specMap_id₃» := P2M_GlobalTheory_TanLinComb_specMap_id__dc6e37c072c6
