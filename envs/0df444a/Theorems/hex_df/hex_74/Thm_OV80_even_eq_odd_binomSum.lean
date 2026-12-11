-- Prove2me | Theorems.hex_df.hex_74.Thm_OV80_even_eq_odd_binomSum
-- name    : OV80.even_eq_odd_binomSum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:14:02.908518+00:00
-- url     : https://prove2.me/theorems/df743c81-ee8e-5d96-b176-68228098b172
-- title:
--   Even eq odd binom Sum: Theorem 2 (Alternating Pascal Sum Vanishes for Every `n ≥ 1`, Pure `Nat` Form):
-- statement:
--   Theorem 2 (Alternating Pascal Sum Vanishes for Every `n ≥ 1`, Pure `Nat` Form):
--   For every `n : Nat`, `evenBinomSumTo (n + 1) (n + 1) = oddBinomSumTo (n + 1) (n + 1)`.
--   Together with Theorem 1, this proves the exact `j`-th forward difference of `k ↦ (k % 2)`
--   equals `(-1)^{j-1} 2^{j-1}` for every `j ≥ 1`.
--   Axiom audit: `[propext, Classical.choice, Quot.sound]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV80.even_eq_odd_binomSum` from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L126-L139

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.even_eq_odd_binomSum (n : Nat) :
    evenBinomSumTo (n + 1) (n + 1) = oddBinomSumTo (n + 1) (n + 1) := by sorry
