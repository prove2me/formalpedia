-- Prove2me | Theorems.hex_ff.hex_af.Thm_GlobalTheory_CompanionTheory_SphTheta_InertTorus_nsg_unif_zpow
-- name    : GlobalTheory.CompanionTheory.SphTheta.InertTorus.nsg_unif_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:06.692433+00:00
-- url     : https://prove2.me/theorems/ffaf5c9b-b5f1-5e89-975e-360bcee3e6a9
-- title:
--   Inert Torus: nsg unif zpow
-- statement:
--   The Inert Torus construction uses the nsg unif zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticExtensionUniformizerValuation.lean#L172-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticExtensionUniformizerValuation.lean#L172-L183

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_a1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionUniformizerValuation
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertTorus
open GlobalTheory.CompanionTheory.NormGauss
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]

theorem GlobalTheory.CompanionTheory.SphTheta.InertTorus.nsg_unif_zpow (hd : Module.finrank F E = 2)
    (h1 : ord (algebraMap F E (unifUnit F : F)) = 1) {η : Fˣ →* ℂˣ}
    (hη : ∀ a, ((η a : ℂˣ) : ℂ) = GL2LocalData.nsg E (a : F)) (D : ℤ) :
    GL2LocalData.nsg E ((GLnLocal.uniformizer F : F) ^ D) = (-1 : ℂ) ^ D := by sorry
