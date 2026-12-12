-- Prove2me | Theorems.hex_f0.hex_6c.Thm_SymBoolDeficit_corollary_1_4
-- name    : SymBoolDeficit.corollary_1_4
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T18:37:28.188403+00:00
-- url     : https://prove2.me/theorems/f06c8d93-ef4b-559c-9bc5-2be6196dcc48
-- title:
--   Corollary 1.4: symmetric $t$-resilient functions are parity for $t\ge Cn^{1/3}(\log n)^{2/3}$
-- statement:
--   A Boolean function $f:\{0,1\}^n\to\{0,1\}$ is **$t$-resilient** if it stays balanced after any $t$ of its inputs are fixed: for every set $S$ of $t$ coordinates and every assignment of values to them, exactly half of the inputs consistent with the assignment have $f=1$. Its sign form is $u=2f-1$, and $\chi_{[n]}(x)=(-1)^{|x|}$ is parity.
--
--   **Corollary.** There is an absolute constant $C>0$ such that, for every positive integer $n$ and every integer $t$ with
--   $$C\,n^{1/3}(\log n)^{2/3}\le t\le n,$$
--   every symmetric $t$-resilient function on $n$ variables has sign form $\chi_{[n]}$ or $-\chi_{[n]}$.
--
--   This answers, up to the threshold, the question of Chor et al. and Gopalakrishnan–Hoffman–Stinson on the resiliency beyond which parity and its negative are the only symmetric resilient functions.
-- source:
--   X. Sun, C. Wang, *Degree Lower Bounds for Symmetric Boolean Functions: Breaking the Prime-Gap Barrier*, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446v1, Section 1.2, Corollary 1.4

import Mathlib
import Definitions.hex_aa.hex_cc.Def_SymBoolDeficit_Cube

namespace SymBoolDeficit
theorem corollary_1_4 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ,
      C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) ≤ t → t ≤ n →
      ∀ f : Cube n → Bool, IsSymmetric f → IsResilient t f →
        signForm f = parity ∨ signForm f = (fun x => -parity x) := by sorry
end SymBoolDeficit
