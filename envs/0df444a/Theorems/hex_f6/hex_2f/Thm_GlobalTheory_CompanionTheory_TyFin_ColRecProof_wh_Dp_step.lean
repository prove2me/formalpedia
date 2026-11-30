-- Prove2me | Theorems.hex_f6.hex_2f.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_wh_Dp_step
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_Dp_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:26:31.805703+00:00
-- url     : https://prove2.me/theorems/f62f74d6-7168-588d-94ff-ca19abae256c
-- title:
--   Col Rec Proof: wh Dp step
-- statement:
--   The Col Rec Proof construction uses the wh Dp step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L157-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L157-L168

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_Dp_step {N k a : ℕ} (ha : a < k) (hk : k < N) (ψ₀ : AddChar K ℂ) (χ : GL (Fin N) K → ℂ)
    (hψ : ψ₀ ≠ 1) :
    wh (Dp N k a) (cutE K N k) ψ₀ χ = wh (Dp N k (a + 1)) (cutE K N k) ψ₀ χ +
      ∑ t ∈ Finset.univ.erase (0 : K), wh (Dp N k (a + 1))
        (fun i j => cutE K N k i j + if i = ⟨a, ha.trans hk⟩ ∧ j = ⟨k, hk⟩ then t else 0) ψ₀ χ := by sorry
