-- Prove2me | Theorems.hex_e6.hex_0f.Thm_AugmentedRank_symbMem_imp_powMem_of_homogeneous
-- name    : AugmentedRank.symbMem_imp_powMem_of_homogeneous
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:17.475102+00:00
-- url     : https://prove2.me/theorems/e60f9c84-92e2-57ef-ac73-bcad2fa9c808
-- title:
--   Mengerian lemma
-- statement:
--   **Mengerian lemma.** If the order function is homogeneous, then `I^(t) = I^t` for all `t`. Proof: strong induction on `∑ aᵢ`. Let `j < k` be maximal with `x^a ∈ I^j`. If removing one unit of some coordinate drops `x^a` out of `I^j`, induction gives a light cover. Otherwise, adding up packings of `j` edges in each `a - eᵢ` (over the support `S` of `a`) and one edge inside `S` gives `|S| j + 1` edges in `|S| a`, contradicting homogeneity.
--
--   _Role:_ part of a Lean formalisation of the main theorem of M. Nasernejad and J. T. Toledo, An augmented-rank criterion for normally torsion-freeness of square-free monomial ideals, arXiv:2612.01060: for a square-free monomial ideal I, if I^t = I^(t) for t up to ⌈r/2⌉ (r the mod-2 augmented rank), then I^t = I^(t) for all t. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Basic.lean#L153-L241

import Mathlib
import Definitions.hex_e6.hex_43.Def_AR_Basic

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.symbMem_imp_powMem_of_homogeneous
    (hom : ∀ (a : Fin n → ℕ) (m N : ℕ), 0 < N → PowMem E m a → PowMem E (N * m + 1) (N • a) →
      PowMem E (m + 1) a) :
    ∀ (a : Fin n → ℕ) (k : ℕ), SymbMem E k a → PowMem E k a := by sorry
