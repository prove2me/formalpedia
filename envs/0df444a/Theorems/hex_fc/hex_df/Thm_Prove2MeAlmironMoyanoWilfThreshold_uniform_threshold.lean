-- Prove2me | Theorems.hex_fc.hex_df.Thm_Prove2MeAlmironMoyanoWilfThreshold_uniform_threshold
-- name    : Prove2MeAlmironMoyanoWilfThreshold.uniform_threshold
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:28:02.814238+00:00
-- url     : https://prove2.me/theorems/fcdf8ecb-30d3-5f34-bb7f-3eb1e3198b30
-- title:
--   Uniform normalized-module threshold equals multiplicity
-- statement:
--   For any numerical semigroup S, the smallest positive integer k for which every normalized S-module has nonnegative Wilf value at k is the multiplicity of S. [Original source](https://arxiv.org/html/2012.01358v3#S4.SS2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/MODULE-THRESHOLDS.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/LEAN.md)
-- source:
--   Almirón–Moyano-Fernández, Question 4.13, https://arxiv.org/html/2012.01358v3#S4.SS2

import Definitions.hex_84.hex_70.Def_Prove2MeAlmironMoyanoWilfThreshold

open Prove2MeAlmironMoyanoWilfThreshold

open scoped BigOperators

theorem Prove2MeAlmironMoyanoWilfThreshold.uniform_threshold (S : Set ℕ) (hS : Semigroup S) :
    IsLeast {k | 0 < k ∧ ∀ D : Set ℕ, ModuleFor S D → 0 ≤ wilfValue D k} (multiplicity S) := by sorry
