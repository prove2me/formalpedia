-- Prove2me | Theorems.hex_e8.hex_e7.Thm_GlobalTheory_mem_of_isometry_eigen_of_dense_iSup
-- name    : GlobalTheory.mem_of_isometry_eigen_of_dense_iSup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:36:49.297333+00:00
-- url     : https://prove2.me/theorems/e8e7f2ea-54c0-51ec-89d0-17076a01083c
-- title:
--   Global Theory: mem of isometry eigen of dense i Sup
-- statement:
--   The Global Theory construction uses the mem of isometry eigen of dense i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemOfIsometryEigenOfDenseISup.lean#L8-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemOfIsometryEigenOfDenseISup.lean#L8-L49

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemOfIsometryEigenOfDenseISup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open GlobalTheory

theorem GlobalTheory.mem_of_isometry_eigen_of_dense_iSup :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : H →L[ℂ] H), (∀ v, ‖U v‖ = ‖v‖) → ∀ (E : ℕ → Submodule ℂ H) (lam : ℕ → ℂ), Function.Injective lam → (∀ m, FiniteDimensional ℂ (E m)) → (∀ m, ∀ e ∈ E m, U e = lam m • e) → Dense ((⨆ m, E m : Submodule ℂ H) : Set H) → ∀ (m : ℕ) (y : H), U y = lam m • y → y ∈ E m := by sorry
