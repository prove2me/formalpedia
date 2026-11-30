-- Prove2me | Theorems.hex_f8.hex_42.Thm_GlobalTheory_EigenSubFree_mem_eigenSub_freeLattice
-- name    : GlobalTheory.EigenSubFree.mem_eigenSub_freeLattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:13.011496+00:00
-- url     : https://prove2.me/theorems/f84265d2-fe53-4e7e-b955-0aded7d19f8b
-- title:
--   Eigen Sub Free: mem eigen Sub free Lattice
-- statement:
--   The Eigen Sub Free construction uses the mem eigen Sub free Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiEigenSublatticeFreeEqDifferentScaled.lean#L39-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiEigenSublatticeFreeEqDifferentScaled.lean#L39-L60

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_77.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiEigenSublatticeFreeEqDifferentScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory GlobalTheory.EigenSubFree
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference Polynomial
variable {C : Type} [Field C] {w : Valuation C ℝ≥0} {S : Type}

theorem GlobalTheory.EigenSubFree.mem_eigenSub_freeLattice [DecidableEq S] (a : S → w.valuationSubring) (r : ℕ) (τ : S)
    (v : Fin r → C) :
    v ∈ eigenSub (W := fun _ => Fin r → C) (freeLattice a r) τ ↔
      ∀ i, ∃ f : Polynomial w.valuationSubring,
        (∀ s, s ≠ τ → f.eval (a s) = 0) ∧ ((f.eval (a τ) : w.valuationSubring) : C) = v i := by sorry
