-- Prove2me | Theorems.hex_fd.hex_c5.Thm_GlobalTheory_CompanionTheory_SplitStandardVector_Wc_std_eq
-- name    : GlobalTheory.CompanionTheory.SplitStandardVector.Wc_std_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:29:40.465435+00:00
-- url     : https://prove2.me/theorems/fdc5f2f3-b97d-5755-b730-9f63318101f2
-- title:
--   Split Standard Vector: Wc std eq
-- statement:
--   The Split Standard Vector construction uses the Wc std eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitStandardVector.lean#L235-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitStandardVector.lean#L235-L275

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
import Definitions.hex_45.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsQuadCharUnramified
import Definitions.hex_37.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdChEOfOrdUnif
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorHalfNeZero
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Definitions.hex_81.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_09.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpan
import Definitions.hex_3f.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCpowLtOne
import Definitions.hex_8e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorSplitPlace
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LfVInert
import Definitions.hex_da.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RamifiedQuadraticExtensionUniformizer
import Definitions.hex_43.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionUniformizerValuationStatement
import Definitions.hex_73.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerMemSphericalSpanStatement
import Definitions.hex_ee.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitStandardVector
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitStandardVector
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] [CharZero F]
  (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E]

theorem GlobalTheory.CompanionTheory.SplitStandardVector.Wc_std_eq (h2 : Module.finrank F E = 2) (hcont : Continuous (algebraMap F E))
    (hord : GroundTheory.LocalField.ord (algebraMap F E (unifUnit F : F)) = 1)
    (χ : AddChar F Circle) (hχ : Ad3.IsStd χ) (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (η : Fˣ →* ℂˣ) (hη : ∀ a, ((η a : ℂˣ) : ℂ) = GL2LocalData.nsg E (a : F)) (c : Eˣ →* ℂˣ)
    (hc : IsUnramifiedChar c) (b : ℂˣ)
    (hb : b ^ 2 = c (Units.map (algebraMap F E).toMonoidHom (unifUnit F))) (g : GL (Fin 2) F) :
    GL2LocalData.Wc χ σ (selfDualMeasure (GL2LocalData.chE E χ)) (GL2LocalData.lamE E χ η) c
                 (Set.indicator {x : E | x ∈ 𝒪[E]} 1) g =
      Spherical.sphericalWhittaker (Circle.coeHom.compAddChar χ) ![b, -b] g := by sorry
