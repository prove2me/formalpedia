-- Prove2me | Theorems.hex_e2.hex_11.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_AvgInf_fibre_cut_nonneg
-- name    : GlobalTheory.CompanionTheory.SiegelND.Coef.AvgInf.fibre_cut_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:55:37.354182+00:00
-- url     : https://prove2.me/theorems/e211f24c-fa25-5c1d-9fa0-f54bc117adde
-- title:
--   Avg Inf: fibre cut nonneg
-- statement:
--   The Avg Inf construction uses the fibre cut nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanGramFibreMeasureExists.lean#L98-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanGramFibreMeasureExists.lean#L98-L163

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureFormulaStatement
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_ef.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureExists
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.AvgInf
variable {V R : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R]

theorem GlobalTheory.CompanionTheory.SiegelND.Coef.AvgInf.fibre_cut_nonneg [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V]
    {μ : Measure V} {ν : Measure R} {q : V → R} {m : R → Measure V} {U : Set V} {B : Set R} (hU : IsOpen U)
    (hB : IsOpen B) (hf : IsFibreFamily μ q id U ν B m) (hq : Measurable q) (hqU : ∀ X, q X ∈ B → X ∈ U)
    {h : V → ℝ} (hc : Continuous h)
    (h0 : ∀ X, 0 ≤ h X) {ρ : R → ℝ} (hρc : Continuous ρ) (hρ0 : ∀ s, 0 ≤ ρ s) (hρB : tsupport ρ ⊆ B)
    (hfin : ∀ s ∈ tsupport ρ, Integrable h (m s)) (hμ : Integrable (fun X => h X * ρ (q X)) μ) :
    Integrable (fun s => ρ s * ∫ X, h X ∂(m s)) ν ∧
      ∫ X, h X * ρ (q X) ∂μ = ∫ s, ρ s * ∫ X, h X ∂(m s) ∂ν := by sorry
