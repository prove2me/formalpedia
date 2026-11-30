-- Prove2me | Theorems.hex_fe.hex_4a.Thm_GlobalTheory_EigenSubFree_eigenSub_freeLattice
-- name    : GlobalTheory.EigenSubFree.eigenSub_freeLattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:30:46.884802+00:00
-- url     : https://prove2.me/theorems/fe4a6960-7190-5377-87e6-9dd7bfa7c873
-- title:
--   Eigen Sub Free: eigen Sub free Lattice
-- statement:
--   The Eigen Sub Free construction uses the eigen Sub free Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiEigenSublatticeFreeEqDifferentScaled.lean#L62-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiEigenSublatticeFreeEqDifferentScaled.lean#L62-L92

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

theorem GlobalTheory.EigenSubFree.eigenSub_freeLattice [Fintype S] [DecidableEq S] (a : S → w.valuationSubring) (r : ℕ)
    (τ : S) (ha : Function.Injective a) :
    eigenSub (W := fun _ => Fin r → C) (freeLattice a r) τ =
      flatLattice (r := r) a τ (diffGen a τ) := by sorry
