-- Prove2me | Theorems.hex_e8.hex_f7.Thm_GlobalTheory_AbDual_one_left_comp
-- name    : GlobalTheory.AbDual.one_left_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:29:45.345891+00:00
-- url     : https://prove2.me/theorems/e8f7f101-872f-5aec-9ada-cd166585e697
-- title:
--   Ab Dual: one left comp
-- statement:
--   The Ab Dual construction uses the one left comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLeftFst.lean#L47-L57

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

theorem GlobalTheory.AbDual.one_left_comp (hφ : IsGrpPullback G' G b φ) {X : Scheme.{0}} {s : X ⟶ S'} {s₀ : X ⟶ S}
    (hs : s ≫ b = s₀) : (1 : Over.mk s ⟶ G').left ≫ φ = (1 : Over.mk s₀ ⟶ G).left := by sorry
