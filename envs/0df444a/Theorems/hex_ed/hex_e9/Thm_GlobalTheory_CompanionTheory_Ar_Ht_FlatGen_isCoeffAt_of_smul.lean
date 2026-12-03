-- Prove2me | Theorems.hex_ed.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Ht_FlatGen_isCoeffAt_of_smul
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.FlatGen.isCoeffAt_of_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:03:04.527638+00:00
-- url     : https://prove2.me/theorems/ede90fa3-ebca-5829-abe2-c611bdce25c5
-- title:
--   Flat Gen: is Coeff At of smul
-- statement:
--   The Flat Gen construction uses the is Coeff At of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatUnitOfSplitRootLines.lean#L105-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatUnitOfSplitRootLines.lean#L105-L114

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_22.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBoundStatement
import Definitions.hex_d7.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsClopenIrreducibleCptStatement
import Definitions.hex_a1.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointFactorsOpenStatement
import Definitions.hex_90.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGenericIsGenericPoint
import Definitions.hex_2b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentMatchesModelComponentStatement
import Definitions.hex_1f.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparisonStatement
import Definitions.hex_4c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagCmTypeLatticeComparison
import Definitions.hex_9e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExteriorCoeffBaseChangeCompat
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagDegreeStatement
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
import Definitions.hex_b7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatUnitOfSplitRootLines
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_04.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_aeval_cmon_3b7d97b0e271
import Theorems.hex_bb.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_cmon_50792c0939e4
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.FlatGen
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres (homog_cmon aeval_cmon)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {K : Type} [Fintype K]
  {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem GlobalTheory.CompanionTheory.Ar.Ht.FlatGen.isCoeffAt_of_smul {V : Type} [AddCommGroup V] [Module Ω V] {A B : Lat ξ V} {p q : ℕ} {a a' : ⋀[Ω]^p V}
    {b b' : ⋀[Ω]^q V} {x : Cpt ξ} {d₁ d₂ : Ω} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) (ea : a' = d₁ • a) (eb : b' = d₂ • b)
    (h : IsCoeffAt A B p q a' b' x 1) : IsCoeffAt A B p q a b x (d₁ / d₂)⁻¹ := by sorry
