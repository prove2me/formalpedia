-- Prove2me | Theorems.hex_fa.hex_08.Thm_PositivityTheory_Xgn_MaximalTorusFibre_field_case
-- name    : PositivityTheory.Xgn.MaximalTorusFibre.field_case
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:57:54.826038+00:00
-- url     : https://prove2.me/theorems/fa081584-ffe3-5eeb-8047-100bf0abf8ff
-- title:
--   Maximal Torus Fibre: field case
-- statement:
--   The Maximal Torus Fibre construction uses the field case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MaximalTorusInFibre.lean#L149-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/MaximalTorusInFibre.lean#L149-L194

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_fe.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_IBIsKernel
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_4d.hex_6a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MaximalTorusInFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MaximalTorusFibre
open GlobalTheory.TorusToProper ReciprocityTheory.ChartRestriction.G.Out.GtBCPf ReciprocityTheory.ChartRestriction.G.Out.PullGtPf
variable {K : Type} [Field K] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem PositivityTheory.Xgn.MaximalTorusFibre.field_case [Module.Free ℤ X] [Module.Finite ℤ X] {G : Over (Sp K)} [GrpObj G]
    (v : splitTorus (Sp K) X ⟶ G) [IsMonHom v]
    (hv : ∀ (A : Type) [CommRing A] [Algebra K A] (t : sp K A ⟶ splitTorus (Sp K) X), t ≫ v = 1 → t = 1)
    (τ : TorusExtension G) (hr : letI := τ.addCommGroup; Module.finrank ℤ τ.X ≤ Module.finrank ℤ X)
    (A : Type) [CommRing A] [Algebra K A] (p : sp K A ⟶ G) :
    letI := τ.grpB; p ≫ τ.q = 1 ↔ ∃ t : sp K A ⟶ splitTorus (Sp K) X, t ≫ v = p := by sorry
