-- Prove2me | Theorems.hex_e1.hex_76.Thm_GlobalTheory_GaugeEx_TsProd_isProd_sets
-- name    : GlobalTheory.GaugeEx.TsProd.isProd_sets
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:12:17.496848+00:00
-- url     : https://prove2.me/theorems/e176f407-ce38-526c-93ce-4fbc3b67d6e0
-- title:
--   Ts Prod: is Prod sets
-- statement:
--   The Ts Prod construction uses the is Prod sets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicTwoStepMeasureIsRestrictedProductLocal.lean#L60-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicTwoStepMeasureIsRestrictedProductLocal.lean#L60-L85

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_a3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicPropertiesStatement
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticUnitaryLocalComponents
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSectionStatement
import Definitions.hex_f2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompactsStatement
import Definitions.hex_2e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVectorStatement
import Definitions.hex_cd.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralWittTheoremAlmostAllPlacesStatement
import Definitions.hex_d4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaChangeSetsOutsideFiniteSetStatement
import Definitions.hex_98.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductTailSplitFiniteFactorsStatement
import Definitions.hex_36.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TailProdMulOfLatticeMassMulStatement
import Definitions.hex_1a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralOrthogonalComplementPairIndepGroupElemeStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyIntegralOrthogonalComplementPairStatement
import Definitions.hex_3d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticFormOrbitRationalVectorEqStatement
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalComponentsAdelicUnitaryElementStatement
import Definitions.hex_5f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousUnitaryTwoStepVectorAndTranslatePairStatement
import Definitions.hex_58.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureIsRestrictedProductLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.TsProd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E)

theorem GlobalTheory.GaugeEx.TsProd.isProd_sets {n M : ℕ} {ν : Measure (Fin n → Fin M → AF F ⊗[F] E)}
    {mi : Measure (Fin n → Fin M → Ainf F ⊗[F] E)}
    {mv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fin M → Fv F v ⊗[F] E)}
    (h : IsProd b ν mi mv) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin n → Fin M → Fv F v ⊗[F] E))
    (hA : ∀ v, MeasurableSet (A v)) (hAe : ∀ᶠ v in Filter.cofinite, A v = latV b v)
    (hAm : ∀ v ∉ S, mv v (A v) = mv v (latV b v))
    (fi : (Fin n → Fin M → Ainf F ⊗[F] E) → ℝ≥0∞)
    (fv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → Fv F v ⊗[F] E) → ℝ≥0∞)
    (hfi : Measurable fi) (hfv : ∀ v, Measurable (fv v)) :
    ∫⁻ X in {X | ∀ v ∉ S, projV v (projFin X) ∈ A v},
        fi (projInf X) * ∏ v ∈ S, fv v (projV v (projFin X)) ∂ν =
      (∫⁻ Y, fi Y ∂mi) * (∏ v ∈ S, ∫⁻ Y, fv v Y ∂(mv v)) * tailProd b mv S := by sorry
