-- Prove2me | Theorems.hex_f0.hex_98.Thm_MindUpload_CoarsenedReadout_exactRectifiedTotalAfterCoarsening
-- name    : MindUpload.CoarsenedReadout.exactRectifiedTotalAfterCoarsening
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T01:03:43.260326+00:00
-- url     : https://prove2.me/theorems/f098bc11-28c4-51d8-85a6-a629ac5fa26f
-- title:
--   Which rectified totals are compatible with a preserved group mean and finite cell bounds?
-- statement:
--   In a coarse model of a group of $n$ cells, only the total $T$ of their pre-activation values is retained. Let each fine-scale value $x_i$ be an integer in $[-D,U]$, with nonnegative integer bounds $D$ and $U$. The fine-scale readout is the rectified total $\sum_{i=1}^{n}\max(0,x_i)$. For a proposed integer readout $P$, prove that such a fine-scale configuration exists with pre-activation total $T$ and readout $P$ exactly when $P\ge0$, $P-T\ge0$, and there exists an integer $k$ with $0\le k\le n$ such that
--   $$P\le kU \qquad\text{and}\qquad P-T\le(n-k)D.$$
--   The boundary cases $n=0$, $U=0$, and $D=0$ are included. Zero-valued cells may be assigned to either side of the capacity split.
--
--   This is a finite surrogate motivated by C2 of the public research guide, “Reproduce public fly models and test structural errors,” which distinguishes coarser wiring and preservation of total weight. It isolates the limits of retaining a pre-activation average when readout is nonlinear. It does not assume that preserving total synaptic weight in a real circuit necessarily preserves its pre-activation total.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

namespace MindUpload.CoarsenedReadout

theorem exactRectifiedTotalAfterCoarsening
    (n : ℕ) (D U T P : ℤ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    (∃ xs : List ℤ, xs.length = n ∧ xs.sum = T ∧
      (∀ x ∈ xs, -D ≤ x ∧ x ≤ U) ∧ (xs.map fun x => max 0 x).sum = P) ↔
      0 ≤ P ∧ 0 ≤ P-T ∧
      (∃ k : ℕ, k ≤ n ∧ P ≤ (k : ℤ)*U ∧ P-T ≤ (n-k : ℕ)*D) := by sorry

end MindUpload.CoarsenedReadout
