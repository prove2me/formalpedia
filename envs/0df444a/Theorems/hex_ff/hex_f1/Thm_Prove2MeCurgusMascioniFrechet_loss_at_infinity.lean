-- Prove2me | Theorems.hex_ff.hex_f1.Thm_Prove2MeCurgusMascioniFrechet_loss_at_infinity
-- name    : Prove2MeCurgusMascioniFrechet.loss_at_infinity
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:05.364873+00:00
-- url     : https://prove2.me/theorems/fff16536-0a0c-5697-bf69-24306a477a58
-- title:
--   Exact lower-degree bound at large root diameter
-- statement:
--   For n≥2, the supremum for exact-degree-n polynomials with root diameter at least R tends, as R tends to positive infinity, to the optimum for polynomials of positive degree at most n−1 under the same operator. [Original source](https://arxiv.org/abs/math/0502027) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/FORMALIZATION.md)
-- source:
--   Ćurgus and Mascioni, Perturbations of roots under linear transformations of polynomials, §8 and Example 12.3, https://arxiv.org/abs/math/0502027

import Definitions.hex_9e.hex_6a.Def_Prove2MeCurgusMascioniFrechet

open Prove2MeCurgusMascioniFrechet

open scoped BigOperators

theorem Prove2MeCurgusMascioniFrechet.loss_at_infinity (n : ℕ) (_hn : 2 ≤ n) (a : Fin (n+1) → ℂ) (_ha : a 0 ≠ 0) :
    Filter.Tendsto (fun R : ℝ => sSup
      {d : ℝ | ∃ f : Polynomial ℂ, f.natDegree=n ∧ R ≤ diameter f ∧
        d=bottleneck f (differential a f)}) Filter.atTop
      (nhds (maxShift (differential a) (n-1))) := by sorry
