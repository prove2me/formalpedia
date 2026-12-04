-- Prove2me | Theorems.hex_f6.hex_e6.Thm_GlobalTheory_ConstPoint_exists_gtPt_genRelR_field
-- name    : GlobalTheory.ConstPoint.exists_gtPt_genRelR_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:45:28.471003+00:00
-- url     : https://prove2.me/theorems/f6e6a273-2224-5800-9e39-e2b9bd91da20
-- title:
--   Const Point: exists gt Pt gen Rel R field
-- statement:
--   The Const Point construction uses the exists gt Pt gen Rel R field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsGtPtGenRelRField.lean#L168-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsGtPtGenRelRField.lean#L168-L180

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries

theorem GlobalTheory.ConstPoint.exists_gtPt_genRelR_field {R R' A F : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] [CommRing A]
    [IsLocalRing A] [Field F] [Algebra (FractionRing R) F] {f : R →+* R'} {D : Out.DegPre R} {D' : Out.DegPre R'}
    {Φ : D'.P.A.left ⟶ D.P.A.left} (hG : Out.GlobalFnsSt) (gp : IsGrpPullback D'.P.A D.P.A (spMap f) Φ)
    {w : LB.Iso D'.P.L (D.P.L.pull Φ)} (hw : w.IsGen) (e' : D'.X →+ D.X) (e : D.X → D'.X) (he : ∀ x, e' (e x) = x)
    (hc : ∀ y, (D'.c y).left ≫ Φ = spMap f ≫ (D.c (e' y)).left) (s : Sp A ⟶ Sp R')
    (h : Sp A ⟶ Sp F) (hh : h ≫ (Out.TF (R := R) F).hom = s ≫ spMap f) (g₀ : Out.GtPtF D F) :
    ∃ g : Out.GtPt D' (Over.mk s), ∀ x, GenRelR (A := A) w (g.s (e x)) (LB.pullGen _ _ _ (g₀.s x) h) := by sorry
