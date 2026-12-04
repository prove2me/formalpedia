-- Prove2me | Theorems.hex_f0.hex_b8.Thm_GlobalTheory_PicGlue_pull_addDefect
-- name    : GlobalTheory.PicGlue.pull_addDefect
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:51.877748+00:00
-- url     : https://prove2.me/theorems/f0b8eb3e-cd18-51c4-bc8e-13a668723dec
-- title:
--   Pic Glue: pull add Defect
-- statement:
--   The Pic Glue construction uses the pull add Defect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditivePicClassOfLocallyAdditive.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditivePicClassOfLocallyAdditive.lean#L26-L31

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_06.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhiskerLeftIsOpenImmersionRange
import Definitions.hex_0a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPicardClassZeroOfLocallyZeroStatement
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePicClassOfLocallyAdditive
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PicGlue
variable {S : Scheme.{0}}

theorem GlobalTheory.PicGlue.pull_addDefect (A T : Over S) [GrpObj A] (c : Pic (A ⊗ T).left) {Z : Over S} (u : Z ⟶ A ⊗ (A ⊗ T)) :
    CechPic.pull u.left (addDefect A T c) =
      CechPic.pull (lift ((u ≫ fst _ _) * (u ≫ snd _ _ ≫ fst _ _)) (u ≫ snd _ _ ≫ snd _ _)).left c -
      CechPic.pull (lift (u ≫ fst _ _) (u ≫ snd _ _ ≫ snd _ _)).left c -
      CechPic.pull (lift (u ≫ snd _ _ ≫ fst _ _) (u ≫ snd _ _ ≫ snd _ _)).left c := by sorry
