-- Prove2me | Theorems.hex_f9.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_snocMultilin_apply
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Push.snocMultilin_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:08:02.813042+00:00
-- url     : https://prove2.me/theorems/f916b8b0-1424-5f50-b29d-a0f3c2d782ee
-- title:
--   Push: snoc Multilin apply
-- statement:
--   The Push construction uses the snoc Multilin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGrassmannPushOfInputs.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGrassmannPushOfInputs.lean#L84-L88

import Mathlib
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_ac.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassPush
import Definitions.hex_2a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagGrassPush
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
import Definitions.hex_9c.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVandCount
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_3e.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermAppendSnoc
import Definitions.hex_4a.hex_94.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointsIntegralProductFormulaStatement
import Definitions.hex_66.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGrassmannPushOfInputs
import Theorems.hex_c2.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isSmoothHerm_constLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Push
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} {P : Ideal (MRing ι)} {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Giv.Push.snocMultilin_apply (hI : IsIntersectionFamily I) (hP : IsArithVar P (n + 1)) (v : Fin n → K → ℤ) :
    snocMultilin hI hP (isSmoothHerm_constLine (-Real.log ((2 : ℕ) : ℝ))) v =
      Real.log ((2 : ℕ) : ℝ) * ptsIntegral P (pot fun i => fsHerm ι (v i)) (fun _ => 1) := by sorry
