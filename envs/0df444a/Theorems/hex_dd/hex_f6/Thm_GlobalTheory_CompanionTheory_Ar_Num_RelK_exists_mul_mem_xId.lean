-- Prove2me | Theorems.hex_dd.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Num_RelK_exists_mul_mem_xId
-- name    : GlobalTheory.CompanionTheory.Ar.Num.RelK.exists_mul_mem_xId
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T04:23:22.408804+00:00
-- url     : https://prove2.me/theorems/ddf6495b-5e47-5cd3-8398-d3cab8f5472b
-- title:
--   Rel K: exists mul mem x Id
-- statement:
--   The Rel K construction uses the exists mul mem x Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverModPLatticePermuted.lean#L130-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverModPLatticePermuted.lean#L130-L137

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_69.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementAStatement
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementDStatement
import Definitions.hex_8c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamiliesGlueToBundleStatement
import Definitions.hex_89.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleProductStatement
import Definitions.hex_43.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleChartGenericComparisonStatement
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleIntersectionSymmetryStatement
import Definitions.hex_74.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFactsStatement
import Definitions.hex_c5.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBundleIntersectionStatement
import Definitions.hex_8d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticePermuted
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.RelK
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F]
  {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) {R : Subalgebra o Ω} {p : ℕ} {w : Ω}

theorem GlobalTheory.CompanionTheory.Ar.Num.RelK.exists_mul_mem_xId (hb : D.Base R p w) {χ : F → Ω} (hχ : ∀ a, χ a ∈ R) (i : Fin n) :
    ∃ m : ℕ, ∀ c ∈ R, (p : Ω) ^ m * c ∈ D.xId χ i := by sorry
