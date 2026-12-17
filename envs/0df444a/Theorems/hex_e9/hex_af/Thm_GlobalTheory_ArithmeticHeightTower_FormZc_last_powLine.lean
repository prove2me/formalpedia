-- Prove2me | Theorems.hex_e9.hex_af.Thm_GlobalTheory_ArithmeticHeightTower_FormZc_last_powLine
-- name    : GlobalTheory.ArithmeticHeightTower.FormZc.last_powLine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:01:03.57094+00:00
-- url     : https://prove2.me/theorems/e9af9936-0347-547f-a559-98f7f783ec23
-- title:
--   Form Zc: last pow Line
-- statement:
--   The Form Zc construction uses the last pow Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ArakelovCycleHeights/CycleHeightFormulas/CombLineSingle.lean#L63-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ArakelovCycleHeights/CycleHeightFormulas/CombLineSingle.lean#L63-L98

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_72.hex_b4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_CycleHeightFormulas_TopSelfTower
import Definitions.hex_72.hex_22.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RationalityOfResolutionStatement
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_5a.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfCntEq
import Definitions.hex_8d.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleCodimensionOne
import Definitions.hex_9e.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCurveIntersectionFormula
import Definitions.hex_24.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightEqOfFullIntersectionSystem
import Definitions.hex_a0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPolarizationIdentity
import Definitions.hex_f5.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepTensorPower
import Definitions.hex_24.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadExists
import Definitions.hex_c9.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleReadCombination
import Definitions.hex_7b.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCyclePointDictionary
import Definitions.hex_4f.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleRationalExistsStatement
import Definitions.hex_7b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleOfRationalStatement
import Definitions.hex_da.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanIntegralEqStatement
import Definitions.hex_27.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanIntegrableOnStatement
import Definitions.hex_95.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsFurther
import Definitions.hex_6d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPointLengthFormula
import Definitions.hex_0c.hex_37.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_CycleHeightFormulas_CombLineSingle
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_f6.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_constLine_57fa38cec3e1
import Theorems.hex_4c.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_powLine_0fa680ec5448
import Theorems.hex_e0.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_powLine_a_f9bfe1b1482d
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog HermLine IsSmoothHerm IsHorizontal divSupp multAt geoNum charOf ptsIntegral
  IsIntersectionFamily IntersectionSystem IsFullIntersectionSystem)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat RatRStatement)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet (powLine powLine_a constLine isSmoothHerm_powLine isSmoothHerm_constLine)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open GlobalTheory GlobalTheory.ArithmeticHeightTower GlobalTheory.ArithmeticHeightTower.FormZc
variable {m : ℕ} {n : Fin (m + 1) → ℕ}

theorem GlobalTheory.ArithmeticHeightTower.FormZc.last_powLine (II : IntersectionSystem) (hII : IsFullIntersectionSystem II) {W : Ideal (Pol n)} {e : ℕ}
    (hW : Geo.IsArithVar W (e + 1)) {A : HermLine (Bk n)} (hA : IsSmoothHerm A) (r : ℕ) :
    II (Fin (m + 1)) (Bk n) W (e + 1) (Fin.snoc (fun _ : Fin e => A) (powLine A r)) =
      r * II (Fin (m + 1)) (Bk n) W (e + 1) (fun _ => A) := by sorry
