-- Prove2me | Theorems.hex_e7.hex_bd.Thm_P2M_ChowFormHeightComparison__RegularPointExistence_exists_point_of_val_gen_909619dc4638
-- name    : P2M_ChowFormHeightComparison__RegularPointExistence_exists_point_of_val_gen_909619dc4638
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:54:29.360027+00:00
-- url     : https://prove2.me/theorems/e7bdb179-b449-57ec-8bb5-7b290dde87af
-- title:
--   P2 M Chow Form Height Comparison  Regular Point Existence exists point of val gen 909619dc4638: P2 M Chow Form Height Comparison  Regular Point Existence exists point of val gen 909619dc4638
-- statement:
--   The P2 M Chow Form Height Comparison  Regular Point Existence exists point of val gen 909619dc4638 construction uses the P2 M Chow Form Height Comparison  Regular Point Existence exists point of val gen 909619dc4638 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ExistsPointOfValGen.lean#L9-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ExistsPointOfValGen.lean#L9-L75

import Mathlib
import Definitions.hex_59.hex_10.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsPointOfVal
import Definitions.hex_08.hex_00.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ExistsPointOfValGen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.RegularPointExistence

theorem P2M_ChowFormHeightComparison__RegularPointExistence_exists_point_of_val_gen_909619dc4638 {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    (la : HeightOneSpectrum (𝓞 K)) {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation Ω Γ)
    (h2 : ∀ a ∈ la.asIdeal, ν (algebraMap K Ω (a : K)) < 1)
    (A : Subalgebra (𝓞 K) Ω) [Algebra.FiniteType (𝓞 K) A] (hA : ∀ a ∈ A, ν a ≤ 1) {t : A} (ht : t ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (O : ValuationSubring L) (φ : A →+* O),
      (∀ a : 𝓞 K, ((φ (algebraMap (𝓞 K) A a) : O) : L) = algebraMap K L (a : K)) ∧
      (∀ s : A, ν (s : Ω) < 1 → ((φ s : O) : L) ∈ O.nonunits) ∧ φ t ≠ 0 := by sorry

alias «ChowFormHeightComparison₂».«RegularPointExistence».«exists_point_of_val_gen» := P2M_ChowFormHeightComparison__RegularPointExistence_exists_point_of_val_gen_909619dc4638
