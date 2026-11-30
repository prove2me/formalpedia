-- Prove2me | Theorems.hex_e1.hex_a2.Thm_GlobalTheory_InvariantBotOrTop_main
-- name    : GlobalTheory.InvariantBotOrTop.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:08:00.708922+00:00
-- url     : https://prove2.me/theorems/e1a24f4a-2198-41b4-85a8-b2fd2954f106
-- title:
--   Invariant Bot Or Top: main
-- statement:
--   The Invariant Bot Or Top construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantAll.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantAll.lean#L72-L74

import Mathlib
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvariantBotOrTop
open Matrix

theorem GlobalTheory.InvariantBotOrTop.main : ∀ {Γ k K : Type} [inst : Field k] [inst_1 : Field K] [inst_2 : Algebra k K] {r : ℕ} (M : Γ → Matrix (Fin r) (Fin r) k), Submodule.span k (Set.range M) = ⊤ → ∀ (W : Submodule K (Fin r → K)), (∀ (g : Γ), ∀ x ∈ W, Matrix.mulVec (Matrix.map (M g) (⇑(Algebra.algebraMap k K) : k → K)) x ∈ W) → W = ⊥ ∨ W = ⊤ := by sorry
