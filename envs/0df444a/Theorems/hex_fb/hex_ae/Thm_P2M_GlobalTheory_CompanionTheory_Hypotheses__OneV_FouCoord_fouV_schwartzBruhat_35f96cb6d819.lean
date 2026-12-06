-- Prove2me | Theorems.hex_fb.hex_ae.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fouV_schwartzBruhat_35f96cb6d819
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fouV_schwartzBruhat_35f96cb6d819
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:19:31.941665+00:00
-- url     : https://prove2.me/theorems/fbaed8ee-b567-5dd4-bddf-179749321359
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fou V schwartz Bruhat 35f96cb6d819: P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fou V schwartz Bruhat 35f96cb6d819
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fou V schwartz Bruhat 35f96cb6d819 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord fou V schwartz Bruhat 35f96cb6d819 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L353-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L353-L393

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 1
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fouV_schwartzBruhat_35f96cb6d819 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 2 < M →
    ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ → ∀ dx : Measure (Fin 1 → Fin M → AF F ⊗[F] E),
    SdW F E σ M J (AF F) ψ 1 dx → ∀ Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ, IsSchwartzBruhat Φ →
    IsSchwartzBruhat (fouV σ J ψ dx Φ) ∧ ∀ z, fouV σ J ψ dx (fouV σ J ψ dx Φ) z = Φ (-z) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«FouCoord».«fouV_schwartzBruhat» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fouV_schwartzBruhat_35f96cb6d819
