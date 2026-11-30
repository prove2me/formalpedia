-- Prove2me | Theorems.hex_fa.hex_cc.Thm_GlobalTheory_CompanionTheory_MirLevi_match_tmul
-- name    : GlobalTheory.CompanionTheory.MirLevi.match_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:39:04.109746+00:00
-- url     : https://prove2.me/theorems/facc9ec3-da55-57d5-bc69-9bb9f77cc2bb
-- title:
--   Mir Levi: match tmul
-- statement:
--   The Mir Levi construction uses the match tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean#L575-L593
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean#L575-L593

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
open GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.SmGL
open scoped TensorProduct
variable {t : ℕ} (τ : MRep k 0) (σ : GRep k (t + 1))

theorem GlobalTheory.CompanionTheory.MirLevi.match_tmul (m : Mir k (0 + t)) (a : τ.V) (b : σ.V) :
    TensorProduct.congr (eMk τ) (LinearEquiv.refl ℂ σ.V)
      (twist (twist ((rho0 τ σ).comp (iotaH t)) (dpowM (0 + t) 1)) (dpowM (0 + t) (-1 / 2)) m (a ⊗ₜ[ℂ] b)) =
    ((rhoR τ σ).comp (iotaG t)) m (TensorProduct.congr (eMk τ) (LinearEquiv.refl ℂ σ.V) (a ⊗ₜ[ℂ] b)) := by sorry
