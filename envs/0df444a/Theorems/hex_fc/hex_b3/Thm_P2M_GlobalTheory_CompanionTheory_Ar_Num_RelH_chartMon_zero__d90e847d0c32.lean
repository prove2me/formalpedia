-- Prove2me | Theorems.hex_fc.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Num_RelH_chartMon_zero__d90e847d0c32
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Num_RelH_chartMon_zero__d90e847d0c32
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T04:24:14.159136+00:00
-- url     : https://prove2.me/theorems/fcb3454d-bd59-5ef8-a9d2-83144b835f39
-- title:
--   P2 M Global Theory Companion Theory Ar Num Rel H chart Mon zero  d90e847d0c32: P2 M Global Theory Companion Theory Ar Num Rel H chart Mon zero  d90e847d0c32
-- statement:
--   The P2 M Global Theory Companion Theory Ar Num Rel H chart Mon zero  d90e847d0c32 construction uses the P2 M Global Theory Companion Theory Ar Num Rel H chart Mon zero  d90e847d0c32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverModPLatticeCharacter.lean#L113-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverModPLatticeCharacter.lean#L113-L114

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_8a.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleFramesStatement
import Definitions.hex_43.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleChartGenericComparisonStatement
import Definitions.hex_99.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericLinearEquivStatement
import Definitions.hex_78.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeCoordinateGeneratorStatement
import Definitions.hex_89.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleProductStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_93.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.RelH
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Num_RelH_chartMon_zero__d90e847d0c32 (x : (Σ k, ι k) → Ω) (c : ∀ k, ι k) : chartMon x c (0 : K → ℤ) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Num».«RelH».«chartMon_zero'» := P2M_GlobalTheory_CompanionTheory_Ar_Num_RelH_chartMon_zero__d90e847d0c32
