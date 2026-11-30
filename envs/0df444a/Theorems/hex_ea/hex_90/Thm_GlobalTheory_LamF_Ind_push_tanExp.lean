-- Prove2me | Theorems.hex_ea.hex_90.Thm_GlobalTheory_LamF_Ind_push_tanExp
-- name    : GlobalTheory.LamF.Ind.push_tanExp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:24:44.955331+00:00
-- url     : https://prove2.me/theorems/ea90d162-6cc4-5a89-b83e-997a1d7fd16d
-- title:
--   Ind: push tan Exp
-- statement:
--   The Ind construction uses the push tan Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/EqZeroOfPow.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/EqZeroOfPow.lean#L29-L35

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_47.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PointsSumsEqProducts
import Definitions.hex_28.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMulEquivPointsOfIsGrpPullback
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
noncomputable section
open GlobalTheory GlobalTheory.LamF GlobalTheory.LamF.Ind
open GlobalTheory.SqZero GlobalTheory.LieComb
variable {R : Type} [CommRing R] {S : Scheme.{0}} (f : Sp R ⟶ S)
variable {f} {G : Over S} {G' : Over (Sp R)} [GrpObj G] [GrpObj G'] [IsCommMonObj G]
  [IsCommMonObj G'] {φ : G'.left ⟶ G.left}

theorem GlobalTheory.LamF.Ind.push_tanExp (Φ : (epsR R ⟶ G') ≃* (Over.mk ((epsR R).hom ≫ f) ⟶ G))
    (hΦ : ∀ x, (Φ x).left = x.left ≫ φ) {n : ℕ} (v : Fin n → (epsR R ⟶ G')) (c : Fin n → R) :
    Φ (tanExp v c) = ∏ i, scaleOver f (c i) ≫ Φ (v i) := by sorry
