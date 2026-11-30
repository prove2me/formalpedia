-- Prove2me | Theorems.hex_f3.hex_d0.Thm_ThreeSumFuture_hankel_support_threshold
-- name    : ThreeSumFuture.hankel_support_threshold
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T03:47:44.159136+00:00
-- url     : https://prove2.me/theorems/f3d02372-09c9-532b-a04d-761eae1d6570
-- title:
--   Exact overflow and membership tests from positive integer 3SUM moments
-- statement:
--   For a finite set A of distinct integer modes with positive integer weights, the order-d leading Hankel determinant of their moments is nonzero exactly when A has at least d elements. Weighting each mode s by an additional factor (s−a)^2 gives the same threshold for the modes other than a. The two tests permit a reporter to identify groups exceeding a fixed support cap and to decide membership on every other group, including the empty group.
-- source:
--   Positive-weight refinement of the integer Hankel reporter in ThreeSum.FiniteMomentZeroDetector. The Vandermonde and weighted Gram identities are classical. Application to detecting overflow without an a priori support cap in weighted-cache 3SUM. See https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/ThreeSum/FiniteMomentZeroDetector.lean .

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section

open Matrix
open scoped BigOperators Matrix

set_option maxHeartbeats 200000

theorem ThreeSumFuture.hankel_support_threshold (A : Finset ℤ) (w : ℤ → ℤ) (hw : ∀ s ∈ A, 0 < w s)
    (a : ℤ) (d : ℕ) :
    let H (u : ℤ → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
      fun i j => ∑ s ∈ A, u s * s ^ (i.val + j.val)
    ((H w).det ≠ 0 ↔ d ≤ A.card) ∧
      ((H (fun s => w s * (s-a)^2)).det ≠ 0 ↔ d ≤ (A.erase a).card) := by sorry
