-- Prove2me | Theorems.hex_f1.hex_0f.Thm_Prove2MeMalek_negative_transform
-- name    : Prove2MeMalek.negative_transform
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:53:51.779132+00:00
-- url     : https://prove2.me/theorems/f10f6f55-2402-5cd6-ad88-a3d4df08ddad
-- title:
--   All-degree inequality for the negative endpoint transform
-- statement:
--   For n ≥ 2, every entrywise nonnegative doubly stochastic n-by-n matrix A and every k ≤ n satisfy σₖ(Tₙ(A)) ≤ σₖ(A), where σₖ is the sum of the k-by-k subpermanents and Tₙ(A) has entries (1−Aᵢⱼ)/(n−1). [Original source](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/malek-subpermanent/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/malek-subpermanent/review-inequalities.md)
-- source:
--   M. Malek’s endpoint conjecture; Cheon and Wanless, permanents survey, §5, p. 324; Minc Conjecture 3 discussion, https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf

import Definitions.hex_50.hex_68.Def_Prove2MeMalek

open Prove2MeMalek

open scoped BigOperators

theorem Prove2MeMalek.negative_transform {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DoublyStochastic A) (k : ℕ) (hk : k ≤ n) :
    subpermanents (negativeTransform A) k ≤ subpermanents A k := by sorry
