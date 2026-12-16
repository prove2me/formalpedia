-- Prove2me | Theorems.hex_eb.hex_02.Thm_P03ATheorem
-- name    : P03ATheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T23:58:27.244227+00:00
-- url     : https://prove2.me/theorems/eb025df9-5e36-5038-ac95-cf31bf40fee6
-- title:
--   Exact kernel histogram for a fixed leading semilinear coefficient
-- statement:
--   For a finite field extension E/K of degree D and an automorphism with fixed field K, consider sums of the first t+1 automorphism powers with nonzero fixed leading coefficient and all lower coefficients free, where $0\le t\le D$. The kernel has K-dimension at most t. Every t-plane is the kernel of exactly one coefficient tuple. If $N_j$ counts tuples of kernel dimension j, then for $0\le r\le t$, $\sum_{j=0}^t {j\brack r}_q N_j={D\brack r}_q |E|^{t-r}$. Gaussian coefficients count subspaces over K.
-- source:
--   P03, semilinear operators, 20261206T084730Z.

import Definitions.hex_f0.hex_35.Def_P03AResult

theorem P03ATheorem : ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Fintype K] [Fintype E]
    (σ : E ≃ₐ[K] E) (a : E) (t : ℕ), KernelCensus.Fixed σ → a ≠ 0 →
    t ≤ Module.finrank K E → KernelCensus.Census σ a t := by sorry
