-- Prove2me | Theorems.hex_fd.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_PairIsoK_spMap_inj
-- name    : GlobalTheory.CompanionTheory.Ar.PairIsoK.spMap_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:40:25.300478+00:00
-- url     : https://prove2.me/theorems/fd6e7427-1036-5bf6-8d22-6773ecea5d08
-- title:
--   Pair Iso K: sp Map inj
-- statement:
--   The Pair Iso K construction uses the sp Map inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/PairIso.lean#L216-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/PairIso.lean#L216-L218

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_8c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCompactificationInteriorPointStatement
import Definitions.hex_ca.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptMultihomogFormStatement
import Definitions.hex_5a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompareStatement
import Definitions.hex_5d.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptFlagStatement
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_78.hex_ad.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HodgeCompactPullback
import Definitions.hex_60.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtensionStatement
import Definitions.hex_60.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeHostAutPermutationStatement
import Definitions.hex_e1.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompareStatement
import Definitions.hex_02.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_JNormal
import Definitions.hex_28.hex_b3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflag
import Definitions.hex_12.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TIdeal
import Definitions.hex_df.hex_7d.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_PairIso
import Theorems.hex_f7.hex_bd.Thm_GlobalTheory_FamRep_spMap_inj
import Theorems.hex_66.hex_05.Thm_GlobalTheory_FullPoint_spMap_inj
import Theorems.hex_47.hex_66.Thm_GlobalTheory_KS_KerZero_spMap_inj
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_LevelGroup_spMap_inj
import Theorems.hex_6c.hex_5f.Thm_GlobalTheory_Reg_CellChart_spMap_inj
import Theorems.hex_23.hex_2f.Thm_GlobalTheory_ZM_CoordChart_spMap_inj
import Theorems.hex_01.hex_f2.Thm_GlobalTheory_ZM_DenseFib_spMap_inj
import Theorems.hex_f8.hex_d5.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PairIsoK

theorem GlobalTheory.CompanionTheory.Ar.PairIsoK.spMap_inj {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spMap f = spMap g) : f = g := by sorry
