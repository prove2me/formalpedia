-- Prove2me | Theorems.hex_fe.hex_b1.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_phiN_prodPGn_zero
-- name    : GlobalTheory.CompanionTheory.LeibOrd.GLZero.phiN_prodPGn_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:20.716135+00:00
-- url     : https://prove2.me/theorems/feb178f3-8619-5fb8-8a53-8ab25980db94
-- title:
--   GLZero: phi N prod PGn zero
-- statement:
--   The GLZero construction uses the phi N prod PGn zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductLeftRankZero.lean#L218-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiProductLeftRankZero.lean#L218-L226

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ee.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
import Definitions.hex_e9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.GLZero

theorem GlobalTheory.CompanionTheory.LeibOrd.GLZero.phiN_prodPGn_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (i : ℕ) (τ : MRep k (i + 1)) (σ : GRep k 0)
    (h : (i + 1) + 0 = (i + 0) + 1), IsSmooth τ.ρ → IsSmooth σ.ρ →
    MIso (phiN ψ (mcast h (prodPGn τ σ))) (prodPGn (phiN ψ τ) σ) := by sorry
