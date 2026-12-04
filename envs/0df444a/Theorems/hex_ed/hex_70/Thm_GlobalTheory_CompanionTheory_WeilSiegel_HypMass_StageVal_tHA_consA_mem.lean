-- Prove2me | Theorems.hex_ed.hex_70.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_StageVal_tHA_consA_mem
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypMass.StageVal.tHA_consA_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:22:55.29684+00:00
-- url     : https://prove2.me/theorems/ed702f19-2c7d-5666-a1f4-e70f4b5e16d6
-- title:
--   Stage Val: t HA cons A mem
-- statement:
--   The Stage Val construction uses the t HA cons A mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalUnitScalingLatticeMeasure.lean#L128-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalUnitScalingLatticeMeasure.lean#L128-L154

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_82.hex_08.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasures
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_5a.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnitScalingLatticeMeasure
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypMass GlobalTheory.CompanionTheory.WeilSiegel.HypMass.StageVal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypMass.StageVal.tHA_consA_mem (σ : E →ₐ[F] E) (hinv : ∀ x, σ (σ x) = x) {d M n : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (u : (Fv F v ⊗[F] E)ˣ)
    (hc : (u : Fv F v ⊗[F] E) ∈ intK b v) (a : Fin 1 → Fin n → Fv F v ⊗[F] E)
    (Y : Fin n → Fin M → Fv F v ⊗[F] E) :
    actW (Fv F v) σ (hypOne J) (tHA (Fv F v) σ hinv J u) (consA a Y) ∈ latV b v ↔
      (∀ j, (u : Fv F v ⊗[F] E) * a 0 j ∈ intK b v) ∧ Y ∈ latV b v := by sorry
