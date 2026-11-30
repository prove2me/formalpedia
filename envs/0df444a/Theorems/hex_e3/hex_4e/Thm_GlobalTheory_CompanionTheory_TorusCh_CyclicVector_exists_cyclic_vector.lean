-- Prove2me | Theorems.hex_e3.hex_4e.Thm_GlobalTheory_CompanionTheory_TorusCh_CyclicVector_exists_cyclic_vector
-- name    : GlobalTheory.CompanionTheory.TorusCh.CyclicVector.exists_cyclic_vector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:26:03.300124+00:00
-- url     : https://prove2.me/theorems/e34e47b2-8a1e-57dc-8577-359763a9104d
-- title:
--   Cyclic Vector: exists cyclic vector
-- statement:
--   The Cyclic Vector construction uses the exists cyclic vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCyclicVectorOfSeparable.lean#L108-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCyclicVectorOfSeparable.lean#L108-L132

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_f1.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCyclicVectorOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.CyclicVector

theorem GlobalTheory.CompanionTheory.TorusCh.CyclicVector.exists_cyclic_vector : ∀ (K : Type) [Field K] (n : ℕ) (γ : Matrix (Fin n) (Fin n) K),
    γ.charpoly.Separable → ∃ v : Fin n → K, ∀ y : Fin n → K, ∃ h : K[X], y = aeval γ h *ᵥ v := by sorry
