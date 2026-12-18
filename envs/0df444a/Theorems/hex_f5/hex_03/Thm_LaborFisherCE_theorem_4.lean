-- Prove2me | Theorems.hex_f5.hex_03.Thm_LaborFisherCE_theorem_4
-- name    : LaborFisherCE.theorem_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:11.239522+00:00
-- url     : https://prove2.me/theorems/f5035742-b581-5fe4-8ef9-30104b0d4e4c
-- title:
--   Theorem 4 — the optimal solutions of (Labor Market LP) correspond to the competitive equilibria of the linear labor market
-- statement:
--   Let the linear labor market satisfy the standing assumptions ($n,m,k\ge1$, $B_i,E_j>0$, $\sum_iB_i=\sum_jE_j$, $v,c\ge0$) and Assumption 1.
--
--   (a) If $(b,e)$ is an optimal solution of (Labor Market LP) and $(\tilde p,\tilde\beta,\tilde\alpha)$ is an optimal solution of its dual LP (6), then with $p_\ell=e^{\tilde p_\ell}$ the triple $(p,\,x,\,y)$ with $x_{i\ell}=b_{i\ell}/p_\ell$, $y_{j\ell}=e_{j\ell}/p_\ell$ is a competitive equilibrium.
--
--   (b) If $(p,x,y)$ is a competitive equilibrium, then $(b,e)$ with $b_{i\ell}=p_\ell x_{i\ell}$, $e_{j\ell}=p_\ell y_{j\ell}$ is an optimal solution of (Labor Market LP), and $\tilde p=\log p$ is the price part of an optimal solution $(\log p,\tilde\beta,\tilde\alpha)$ of LP (6).
--
--   Together, the optimal solutions of (Labor Market LP) are exactly the spending/earning pairs of the competitive equilibria, and the optimal dual prices are exactly the logarithms of equilibrium prices.
--
--   Differences from the source:
--   - reading: there is a one-to-one correspondence between the optimal solutions of (Labor Market LP) and the competitive equilibria → (a) primal optimum (b,e) and dual optimum (p̃,β̃,α̃) give the CE (e^p̃, b/e^p̃, e/e^p̃); (b) a CE (p,x,y) gives the primal optimum (p⊙x, p⊙y) and the dual optimum's prices log p; reason: the correspondence of the proof (PDF 32–33); it is not a bijection CE ↔ (b,e), since (μp, x/μ, y/μ) is a CE with the same spending and earning for every μ > 0 (Theorem 10, PDF 26)
--   - encoding: variables b_iℓ only for ℓ ∈ L(i) → b : Fin n → Fin k → ℝ with b_iℓ = 0 required for ℓ ∉ L(i); reason: same feasible set and objective
--   - reading: Assumption 1 not repeated in the statement → hypothesis `M.Assumption1` (and v, c ≥ 0 from Definition 1); reason: p. 9: 'we will assume that they hold throughout the paper'; without it equilibrium prices may vanish and the ratios v/p, log c are undefined
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Theorem 4, p. 16

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_3f.hex_8d.Def_LaborFisherCE_LaborMarketLP

/-!
# Theorem 4 — the optimal solutions of (Labor Market LP) are the competitive equilibria

Chaudhury, Kroer, Mehta, Nan and Yang, *Competitive Equilibrium in Labor Economies through the
Lens of Goods and Chores Fisher Markets*, arXiv:2606.15060v1, Theorem 4, p. 16 (proof:
Appendix F.1, pp. 32–33).

"There is a one-to-one correspondence between the optimal solutions of (Labor Market LP) and
the competitive equilibria of the linear labor market."

**Formalization Note.**
* The correspondence is the two-directional one of the proof (pp. 32–33):
  (a) for every optimal `(b, e)` of (Labor Market LP) and every optimal `(p̃, β̃, α̃)` of its dual
  LP (6), the prices `p = exp(p̃)` with `x = b / p`, `y = e / p` form a competitive equilibrium;
  (b) every competitive equilibrium `(p, x, y)` gives the optimal solution
  `(b, e) = (p_ℓ x_iℓ, p_ℓ y_jℓ)` and the optimal dual prices `p̃ = log p`.
  The map `(p, x, y) ↦ (p ⊙ x, p ⊙ y)` is not injective (by Theorem 10, `(μp, x/μ, y/μ)` is a
  competitive equilibrium with the same spending and earning for every `μ > 0`), so the statement
  is not a bijection between the two sets.
* Hypotheses: the standing assumptions (`n, m, k ≥ 1`, `B_i, E_j > 0`, `Σ B = Σ E`, `v, c ≥ 0`;
  pp. 8–9) and Assumption 1 (p. 9), which the paper assumes throughout.
* Variables `b_iℓ` with `ℓ ∉ L(i)` do not exist in the LP; they are fixed to `0` by
  `LinearMarket.LPFeasible`. Natural logarithm `Real.log`; `Real.exp`.
-/

namespace LaborFisherCE

open Finset

/-- **Theorem 4** (arXiv:2606.15060v1, p. 16): (a) every optimal solution `(b, e)` of
(Labor Market LP), with prices `p = exp(p̃)` for any optimal solution `(p̃, β̃, α̃)` of the dual
LP (6), yields the competitive equilibrium `(p, b/p, e/p)`; (b) every competitive equilibrium
`(p, x, y)` yields the optimal solution `(p ⊙ x, p ⊙ y)` of (Labor Market LP), and `log p` is the
price part of an optimal solution of LP (6). -/
theorem theorem_4 {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing)
    (hA : M.Assumption1) :
    (∀ (b : Fin n → Fin k → ℝ) (e : Fin m → Fin k → ℝ) (pt : Fin k → ℝ) (bt : Fin n → ℝ)
        (at' : Fin m → ℝ),
        M.LPOptimal b e → M.LP6Optimal pt bt at' →
        M.IsCE (fun ℓ => Real.exp (pt ℓ)) (fun i ℓ => b i ℓ / Real.exp (pt ℓ))
          (fun j ℓ => e j ℓ / Real.exp (pt ℓ))) ∧
    ∀ (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ),
      M.IsCE p x y →
        M.LPOptimal (fun i ℓ => p ℓ * x i ℓ) (fun j ℓ => p ℓ * y j ℓ) ∧
        ∃ (bt : Fin n → ℝ) (at' : Fin m → ℝ), M.LP6Optimal (fun ℓ => Real.log (p ℓ)) bt at' := by sorry

end LaborFisherCE
