-- Prove2me | Theorems.hex_ee.hex_2c.Thm_GlobalTheory_CompanionTheory_DiracKType0_dirac_ineq0
-- name    : GlobalTheory.CompanionTheory.DiracKType0.dirac_ineq0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:51:04.430689+00:00
-- url     : https://prove2.me/theorems/ee2c23b1-fc37-5292-9eb8-0c81bc8f8397
-- title:
--   Dirac KType0: dirac ineq0
-- statement:
--   The Dirac KType0 construction uses the dirac ineq0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqLeDominantRearrangement.lean#L48-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqLeDominantRearrangement.lean#L48-L201

import Mathlib
import Definitions.hex_ef.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_DiracOfDiracZeroModule
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
import Definitions.hex_80.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiracKHolds
import Definitions.hex_45.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqLeDominantRearrangement
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracKType0
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.InjHw GlobalTheory.CompanionTheory.DiracK
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.DiracKType0.dirac_ineq0 : ∀ {n : ℕ} (lam : Fin n → ℤ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V) (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)),
    IsCoreMod0 (infOf lam) E1 E2 σ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (c : Fin n → Fin n → Matrix ι ι ℂ),
      IsCliff c → ∀ (τ : Fin n → ℝ) (x : ι → V), x ≠ 0 → Formalism.REAL.KHighest (fun _ => true) (yF (kF E1 E2) c) τ x →
        ∑ a, (m0 lam a) ^ 2 ≤ ∑ a, (τ a + rhoV n a) ^ 2 := by sorry
