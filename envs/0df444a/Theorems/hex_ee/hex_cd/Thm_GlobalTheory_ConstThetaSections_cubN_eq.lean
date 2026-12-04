-- Prove2me | Theorems.hex_ee.hex_cd.Thm_GlobalTheory_ConstThetaSections_cubN_eq
-- name    : GlobalTheory.ConstThetaSections.cubN_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:43:38.850872+00:00
-- url     : https://prove2.me/theorems/eecd3563-9b3c-5779-8e26-2ada01ea9212
-- title:
--   Const Theta Sections: cub N eq
-- statement:
--   The Const Theta Sections construction uses the cub N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecValFeTranslate.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecValFeTranslate.lean#L50-L63

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ConstThetaSections
open FrameValue TwistedTheta ConstFam SymmetricSemicharacter CubeValues ReciprocityTheory.ChartRestriction.G.DVR
variable {D : Out.DegPre ℂ} {g : ℕ} {u : HolUnif D.P.A D.P.L g} {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}

theorem GlobalTheory.ConstThetaSections.cubN_eq (h : u.IsAH Hm χ) (j : ℕ) (a m x : Fin g → ℂ) :
    cubN (th D (T := 𝟙_ (Over (Sp ℂ))) pt (chartAt D.P.isLB)) j (u.ex a) (u.ex m) (u.ex x) =
      stU (frU u D.P.isLB (a + j • m + x) * (frU u D.P.isLB (a + j • m))⁻¹ * (frU u D.P.isLB (a + x))⁻¹ *
        frU u D.P.isLB a * ((frU u D.P.isLB (m + x))⁻¹ * frU u D.P.isLB m * frU u D.P.isLB x *
          (frU u D.P.isLB 0)⁻¹) ^ j) := by sorry
