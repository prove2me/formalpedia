-- Prove2me | Theorems.hex_ee.hex_0c.Thm_GlobalTheory_CompanionTheory_SmallFin_exists_cdvr_point
-- name    : GlobalTheory.CompanionTheory.SmallFin.exists_cdvr_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:43:27.341357+00:00
-- url     : https://prove2.me/theorems/ee0c5f3b-0d2f-5b35-8827-3c92ba4d698a
-- title:
--   Small Fin: exists cdvr point
-- statement:
--   The Small Fin construction uses the exists cdvr point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExistsPointOfVal.lean#L126-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ExistsPointOfVal.lean#L126-L333

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtension
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFrameExtensionOfRankZeroSignature
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameLawsOfModuli
import Definitions.hex_86.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NumberFieldFinitePlaceCompletionEmbedding
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_fc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameSectionBound
import Definitions.hex_8e.hex_c9.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_VVAlgebraMapNonneg
import Definitions.hex_59.hex_10.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsPointOfVal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallFin
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.SmallFin.exists_cdvr_point {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    (la : HeightOneSpectrum (𝓞 K)) (ν : Valuation Ω NNReal)
    (h1 : ∀ a : 𝓞 K, ν (algebraMap K Ω (a : K)) ≤ 1)
    (h2 : ∀ a ∈ la.asIdeal, ν (algebraMap K Ω (a : K)) < 1)
    (Gn W N : Finset Ω) (hG : ∀ g ∈ Gn, ν g ≤ 1)
    (hgen : IntermediateField.adjoin K (Gn : Set Ω) = ⊤) (hN : ∀ x ∈ N, x ≠ 0) :
    ∃ (T : CDVR) (io : K →+* T.Fr) (e : ℕ) (_ : OverLa la T.V io e) (_ : T.FinRes)
      (S : Subalgebra K Ω) (ρ : S →+* T.Fr),
      (∀ a : K, ρ (algebraMap K S a) = io a) ∧ (∀ x ∈ Gn, x ∈ S) ∧ (∀ x ∈ W, x ∈ S) ∧ (∀ x ∈ N, x ∈ S) ∧
      (∀ x : S, (x : Ω) ∈ N → ρ x ≠ 0) ∧ (∀ x : S, (x : Ω) ∈ Gn → 0 ≤ vV T.V (ρ x)) ∧
      (∀ x : S, (x : Ω) ∈ Gn → ν x < 1 → ρ x ≠ 0 → 0 < vV T.V (ρ x)) := by sorry
