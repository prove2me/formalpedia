-- Prove2me | Theorems.hex_f4.hex_0a.Thm_GlobalTheory_CompanionTheory_RgBase_Theta_inf_factor
-- name    : GlobalTheory.CompanionTheory.RgBase.Theta.inf_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:18.760434+00:00
-- url     : https://prove2.me/theorems/f40a9f7a-0574-5186-841f-a55373006de5
-- title:
--   Theta: inf factor
-- statement:
--   The Theta construction uses the inf factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaIdentityOfLocalDensities.lean#L296-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaIdentityOfLocalDensities.lean#L296-L316

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_91.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormula
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_c0.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureIntegralStatement
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_97.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIdentityOfLocalDensities
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBase GlobalTheory.CompanionTheory.RgBase.Theta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {J : Matrix (Fin 1) (Fin 1) E}
variable {d : ℕ} {b : Module.Basis (Fin d) F E}

theorem GlobalTheory.CompanionTheory.RgBase.Theta.inf_factor (hS : Scal) (hcm : IsCMExt F E σ) (hJ : IsHermND σ J) {li : Measure (Ainf F)} (hli : IsStdInf li)
    {mi : HermR (Ainf F) σ 1 → Measure (Fin 1 → Fin 1 → Ainf F ⊗[F] E)}
    (hmi : IsGramFib (Ainf F) σ J 1 (coordW (Ainf F) b li 1 1) (coordHerm (Ainf F) σ b li 1) mi)
    {φ : (Fin 1 → Fin 1 → Ainf F ⊗[F] E) → ℝ} (hc : Continuous φ) (hcs : HasCompactSupport φ) (h0 : ∀ X, 0 ≤ φ X)
    (hsu : tsupport φ ⊆ {X | IsUnit (gramR (Ainf F) σ J X).det}) {x : (AF F ⊗[F] E)ˣ} {n : (AF F)ˣ} (hxn : IsNm σ x n)
    {s : Ainf F} (hs : IsUnit s) :
    ∫⁻ Y, ENNReal.ofReal (φ (fun a i => (xI x : Ainf F ⊗[F] E) * Y a i)) ∂(mi (hermScal (Ainf F) σ s)) =
      ENNReal.ofReal (Gi mi φ ((n : AF F).1 * s)) := by sorry
