-- Prove2me | Theorems.hex_eb.hex_9f.Thm_GlobalTheory_CompanionTheory_KFinSmoothBoth_kFin_smooth_both
-- name    : GlobalTheory.CompanionTheory.KFinSmoothBoth.kFin_smooth_both
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:22:59.987584+00:00
-- url     : https://prove2.me/theorems/eb9f24b4-1b28-5803-b8c5-2e79cc86876d
-- title:
--   KFin Smooth Both: k Fin smooth both
-- statement:
--   The KFin Smooth Both construction uses the k Fin smooth both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFinSmoothBoth.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFinSmoothBoth.lean#L13-L22

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVecUnitaryModule
import Definitions.hex_c2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KFiniteVectorsIrreducibleUnitaryUnitaryGroupPQ
import Definitions.hex_3e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFinSmoothBoth
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3a.hex_92.Thm_GlobalTheory_Published_AnalyticOnUJ_smoothVec
import Theorems.hex_c5.hex_f7.Thm_GlobalTheory_Published_HarishChandraModules_smoothVec
import Theorems.hex_1d.hex_4e.Thm_GlobalTheory_Published_KFiniteVectorsUnitary_smoothVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFinSmoothBoth

theorem GlobalTheory.CompanionTheory.KFinSmoothBoth.kFin_smooth_both : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsHCParam lam →
    Formalism.MainNotions.S.IsDS ε lam σ → ∀ v : H, Formalism.MainNotions.S.IsKFin ε σ v →
    v ∈ GlobalTheory.SmoothVecMod.smoothVec ε σ ∧ v ∈ PI.PhMeasCore.smoothVecs (Formalism.REAL.Jm ε) σ := by sorry
