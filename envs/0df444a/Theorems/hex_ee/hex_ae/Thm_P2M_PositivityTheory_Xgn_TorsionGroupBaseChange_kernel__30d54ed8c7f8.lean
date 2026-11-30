-- Prove2me | Theorems.hex_ee.hex_ae.Thm_P2M_PositivityTheory_Xgn_TorsionGroupBaseChange_kernel__30d54ed8c7f8
-- name    : P2M_PositivityTheory_Xgn_TorsionGroupBaseChange_kernel__30d54ed8c7f8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:46:28.464987+00:00
-- url     : https://prove2.me/theorems/eeae4ab5-9e7a-51d1-8ee0-e575471e7318
-- title:
--   P2 M Positivity Theory Xgn Torsion Group Base Change kernel  30d54ed8c7f8: P2 M Positivity Theory Xgn Torsion Group Base Change kernel  30d54ed8c7f8
-- statement:
--   The P2 M Positivity Theory Xgn Torsion Group Base Change kernel  30d54ed8c7f8 construction uses the P2 M Positivity Theory Xgn Torsion Group Base Change kernel  30d54ed8c7f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorsionGroupBaseChange.lean#L29-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TorsionGroupBaseChange.lean#L29-L47

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_04.hex_65.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorsionGroupBaseChange
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorsionGroupBaseChange

theorem P2M_PositivityTheory_Xgn_TorsionGroupBaseChange_kernel__30d54ed8c7f8 {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] {Γ : QFGroup R T}
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Spec (CommRingCat.of R) ⟶ S} {N : ℕ}
    {i : Γ.G.left ⟶ G.left} (h : Γ.IsTorsionAlong G x N i) {Y : Scheme.{0}}
    (b : Y ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ G.left) (hg : g ≫ G.hom = b ≫ x) :
    Kill G N g ↔ ∃ y : Y ⟶ Γ.G.left, y ≫ Γ.G.hom = b ∧ y ≫ i = g := by sorry

alias «PositivityTheory».«Xgn».«TorsionGroupBaseChange».«kernel'» := P2M_PositivityTheory_Xgn_TorsionGroupBaseChange_kernel__30d54ed8c7f8
