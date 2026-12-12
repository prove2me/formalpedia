-- Prove2me | Theorems.hex_fa.hex_b7.Thm_MindUpload_PairedVariance_exactPairedSumDifferenceVariances
-- name    : MindUpload.PairedVariance.exactPairedSumDifferenceVariances
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:39:31.733715+00:00
-- url     : https://prove2.me/theorems/fab75ae4-5bd6-5021-b897-7f185be24138
-- title:
--   Exact consistency of four paired variance reports for two quantities, their sum and difference
-- statement:
--   An audit sees exact variances $A$ and $B$ for two paired quantities, plus reported variances $C$ for their sum and $D$ for their difference. The same centering, scaling and sample are used throughout. To model arbitrary normalized centered values with two available directions, represent each quantity by a vector in $\mathbb R^2$ and its variance by the squared Euclidean norm.
--
--   Given nonnegative $A,B$, prove that two such vectors realizing all four numbers exist if and only if
--   $$ C+D=2(A+B),\qquad (C-D)^2\le16AB. $$
--   The second condition matters in addition to the sum identity: for example $A=1$, $B=4$, $C=10$, $D=0$ passes the sum identity but is impossible. Include the zero-variance cases. This is a numerical consistency check for exact values, not proof of correct pairing, independence, or sample quality; extra restrictions such as a one-dimensional centered space or rounding are not covered.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.PairedVariance

theorem exactPairedSumDifferenceVariances (A B C D : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (∃ x y u v : ℝ, x^2+y^2=A ∧ u^2+v^2=B ∧
      (x+u)^2+(y+v)^2=C ∧ (x-u)^2+(y-v)^2=D) ↔
    C+D=2*(A+B) ∧ (C-D)^2 ≤ 16*A*B := by sorry

end MindUpload.PairedVariance
