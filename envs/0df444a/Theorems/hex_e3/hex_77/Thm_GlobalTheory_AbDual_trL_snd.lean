-- Prove2me | Theorems.hex_e3.hex_77.Thm_GlobalTheory_AbDual_trL_snd
-- name    : GlobalTheory.AbDual.trL_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:29:44.085014+00:00
-- url     : https://prove2.me/theorems/e37703e5-633e-546f-bc17-67f888410ece
-- title:
--   Ab Dual: tr L snd
-- statement:
--   The Ab Dual construction uses the tr L snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L111-L113

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S S' : Scheme.{0}} {b : S' ⟶ S}
variable {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G'] {φ : G'.left ⟶ G.left}

theorem GlobalTheory.AbDual.trL_snd (hφ : IsGrpPullback G' G b φ) (T : Over S') :
    (trL hφ T).left ≫ (snd T G').left ≫ φ = (snd (Over.mk (T.hom ≫ b)) G).left := by sorry
