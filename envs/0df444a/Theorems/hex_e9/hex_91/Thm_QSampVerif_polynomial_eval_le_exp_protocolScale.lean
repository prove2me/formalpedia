-- Prove2me | Theorems.hex_e9.hex_91.Thm_QSampVerif_polynomial_eval_le_exp_protocolScale
-- name    : QSampVerif.polynomial_eval_le_exp_protocolScale
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-16T15:51:10.927475+00:00
-- url     : https://prove2.me/theorems/e99107af-f4fd-536e-a8f6-0ba41b2ee333
-- title:
--   Fixed polynomial overhead is exponential in the security scale
-- statement:
--   For every polynomial $q$ with natural-number coefficients, there is a constant $B\ge 0$ such that
--
--   $$q(\lambda+g)\le e^{B\mu(\lambda,g)}$$
--
--   for every security parameter $\lambda$ and target size $g$. Here $\mu$ is the verifier’s security scale. This converts polynomial complexity bounds into a uniform exponential estimate in the scale.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SecurityParameters.lean#L31-L67

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
import Definitions.hex_cd.hex_0f.Def_CVQC_ProtocolScale

set_option autoImplicit false

open QSampVerif

theorem QSampVerif.polynomial_eval_le_exp_protocolScale (q : Polynomial ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ lam g : ℕ, ((q.eval (lam + g : ℕ) : ℕ) : ℝ) ≤
      Real.exp (B * protocolScale lam g) := by sorry
