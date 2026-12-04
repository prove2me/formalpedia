-- Prove2me | Theorems.hex_ec.hex_62.Thm_MindUploadRounding_double_half_up_effective_shift
-- name    : MindUploadRounding.double_half_up_effective_shift
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T22:33:29.869622+00:00
-- url     : https://prove2.me/theorems/ec62643e-d14c-5ed8-ae36-6ee1bafd0ed0
-- title:
--   Exact threshold crossings caused by double half-up rounding of a reported p-value
-- statement:
--   A manuscript pipeline first rounds an exact nonnegative p-value to a finer grid, then formats it on a coarser decimal grid. Measure the exact value in units of one coarse grid step, writing it as $x$, and let the finer grid have $f=2k$ steps per coarse step, with integer $k>0$. Positive decimal refinement factors satisfy this condition. Both stages use round-half-up, meaning $z\mapsto\lfloor z+1/2\rfloor$ in units of the grid being rounded to.
--
--   Let $D=\lfloor x+1/2\rfloor$ be the direct coarse result and $B=\lfloor\lfloor f x+1/2\rfloor/f+1/2\rfloor$ the two-stage result. Prove $B=\lfloor x+1/2+1/(2f)\rfloor$. In particular, for any integer printed threshold $T$, prove the exact upward-crossing criterion
--   $$D<T\le B\quad\Longleftrightarrow\quad T-\tfrac12-\tfrac{1}{2f}\le x<T-\tfrac12.$$
--   For example, rounding 0.0446 to three decimals and then two gives 0.05; rounding directly to two gives 0.04. The threshold here is a check on printed values, not a rule for deciding statistical significance from a rounded p-value. This does not describe binary floating-point modes or assert that the OpenRI implementation double-rounds.
-- source:
--   mind-upload.com OpenRI public project, Check a reported p-value at its printed precision: https://mind-upload.com/projects/openri/ . The staged half-up pipeline is a synthetic audit case motivated by comparing reported values against their printed precision, not a claim about the actual tool's implementation.

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

namespace MindUploadRounding

theorem double_half_up_effective_shift (x : ℝ) (k T : ℤ) (hk : 0 < k) :
    let f : ℝ := 2 * (k : ℝ)
    let y : ℤ := ⌊f * x + 1/2⌋
    (⌊(y : ℝ) / f + 1/2⌋ = ⌊x + 1/2 + (1/2)/f⌋) ∧
    ((⌊x + 1/2⌋ < T ∧ T ≤ ⌊(y : ℝ) / f + 1/2⌋) ↔
      (T : ℝ) - 1/2 - (1/2)/f ≤ x ∧ x < (T : ℝ) - 1/2) := by sorry
end MindUploadRounding
