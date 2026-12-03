-- Prove2me | Theorems.hex_e6.hex_32.Thm_StrictBoundedRuns_powered_window
-- name    : StrictBoundedRuns.powered_window
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T05:35:48.577481+00:00
-- url     : https://prove2.me/theorems/e632a913-0029-5590-b322-6db5b21de750
-- title:
--   Powered-word window: a guarded power $V^m$ from a native $y$ forces $V$ to fix $y$ or $y+2$ to be large
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), the native condition $x\equiv 9 \pmod{10}$, `walk`, `Follows`, the word clock $\mathrm{wordClock}$ ($\kappa(A)=11$, $\kappa(B)=16$) and the power $V^m$ of the definition bundles `collatzStrictBoundedRuns` and `collatzStrictBoundedRunsPower`.
--
--   **Theorem.** Let $V$ be a nonempty word over $\{A,B\}$, let $m\ge 2$, and let $y\in\mathbb{N}$ with $y\equiv 9 \pmod{10}$ such that the power $V^m$ is followed from $y$, that is, every letter of $V^m$ is guarded at the value reached before it. Then either $V$ fixes $y$,
--
--   $$\mathrm{walk}(V,y)=y,$$
--
--   or
--
--   $$\Bigl(m-1-\tfrac{862}{100000}\Bigr)\,\mathrm{wordClock}(V)+1\;\le\;\log_2(y+2).$$
--
--   In words: unless $y$ is a fixed point of the composite map of $V$, following the $m$-th power forces $y$ to be exponentially large in $m\cdot\mathrm{wordClock}(V)$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR8.lean, sha256 dbed48fc0b33d7c6ee27b8f34600044c78771ff84e109ffce25071683d07c75d (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem powered_window.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_3d.hex_5f.Def_collatzStrictBoundedRunsPower

namespace StrictBoundedRuns

theorem powered_window (V : List Letter) (m y : ℕ)
    (hne : V ≠ []) (hm : 2 ≤ m)
    (hy : Native y) (h : Follows (wordPower V m) y) :
    walk V y = y ∨
      ((m : ℝ) - 1 - (862 : ℝ) / 100000) *
          (wordClock V : ℝ) + 1 ≤
        logTwo ((y : ℝ) + 2) := by sorry

end StrictBoundedRuns
