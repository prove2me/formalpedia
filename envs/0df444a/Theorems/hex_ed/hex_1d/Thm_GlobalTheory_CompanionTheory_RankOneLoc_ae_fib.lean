-- Prove2me | Theorems.hex_ed.hex_1d.Thm_GlobalTheory_CompanionTheory_RankOneLoc_ae_fib
-- name    : GlobalTheory.CompanionTheory.RankOneLoc.ae_fib
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:46.822527+00:00
-- url     : https://prove2.me/theorems/ed1d235e-62fd-5ee9-a315-485d67431266
-- title:
--   Rank One Loc: ae fib
-- statement:
--   The Rank One Loc construction uses the ae fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityOfMassOne.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityOfMassOne.lean#L49-L59

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_7f.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlaces
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_96.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TmulAlgebraMap
import Definitions.hex_fb.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityOfMassOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_f6.Thm_PI_VolStabS_DensGen_ae_fib

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankOneLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {J : Matrix (Fin 1) (Fin 1) E} {b2 : Module.Basis (Fin 2) F E} {δ : E} {D j₀ : F}
  {v : HeightOneSpectrum (𝓞 F)}
  {m : HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin 1 → Fv F v ⊗[F] E)}

theorem GlobalTheory.CompanionTheory.RankOneLoc.ae_fib (h0 : b2 0 = 1) (h1 : b2 1 = δ) (hσ : σ δ = -δ) (hD : δ * δ = algebraMap F E D)
    (hj : J 0 0 = algebraMap F E j₀)
    (hfib : ∀ s, ∀ᵐ X ∂(m (hermScal (Fv F v) σ s)), gramR (Fv F v) σ J X = (hermScal (Fv F v) σ s).1) (s : Fv F v) :
    ∀ᵐ X ∂(m (hermScal (Fv F v) σ s)), ∀ a c : Fv F v, X 0 0 = cd F δ a c →
      algebraMap F (Fv F v) j₀ * (a * a - algebraMap F (Fv F v) D * (c * c)) = s := by sorry
