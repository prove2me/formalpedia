-- Prove2me | Theorems.hex_fc.hex_0d.Thm_PIRLB_main
-- name    : PIRLB.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:55:48.616749+00:00
-- url     : https://prove2.me/theorems/fc0d1529-2915-52aa-b6cb-afa53b2769a0
-- title:
--   Blackbox PIR with preprocessing needs linear online cost
-- statement:
--   Let $(\Pi_\ell)_{\ell \in \mathbb N}$ be schemes with parameters $(n_\ell, k_\ell, s_\ell)$, together with $t_\ell, q_\ell \in \mathbb N$ and $\varepsilon_\ell, \delta_\ell \in \mathbb R$. Assume
--
--   1. $t_\ell / n_\ell \to 0$, that is $t = o(n)$;
--   2. $s_\ell / \log_2(n_\ell + \ell) \to \infty$, that is $s = \omega(\log(n+\ell))$;
--   3. eventually $27 s_\ell \le k_\ell \le 0.19 n_\ell$, $\varepsilon_\ell \ge 2^{4 - s_\ell}$ and $\delta_\ell \le \varepsilon_\ell/3$;
--   4. eventually $\Pi_\ell$ has an oracle-free encoding, its server view fits in $t_\ell$ bits, its server makes at most $q_\ell$ oracle queries online, and it is $\varepsilon_\ell$-correct.
--
--   Then it is not the case that $\Pi_\ell$ is $\delta_\ell$-private against adversaries making at most $q_\ell$ oracle queries for all sufficiently large $\ell$.
--
--   Relative to any oracle, PIR with client preprocessing whose server encoding does not use the oracle cannot answer $k = \Theta(s)$ queries with $o(n)$ total online communication plus server oracle queries, so its amortized online cost is $\Omega(n/s)$.
--
--   **Formalization Note** The paper states $k = \Omega(s)$ and $\varepsilon = \Omega(2^{-s})$; the constants $27$ and $2^{4-s}$ are those its proof uses. Privacy is required only against adversaries making as many oracle queries as the honest server, which includes every polynomial-query adversary and also covers weak PIR.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem main (n k s t q : ℕ → ℕ) (ε δ : ℕ → ℝ) (P : ∀ l, Scheme (n l) (k l) (s l))
    (ht : Tendsto (fun l => (t l : ℝ) / n l) atTop (𝓝 0))
    (hs : Tendsto (fun l => (s l : ℝ) / Real.logb 2 (n l + l)) atTop atTop)
    (hk : ∀ᶠ l in atTop, 27 * s l ≤ k l ∧ (k l : ℝ) ≤ 0.19 * n l)
    (hε : ∀ᶠ l in atTop, (2 : ℝ) ^ (4 - (s l : ℤ)) ≤ ε l)
    (hδ : ∀ᶠ l in atTop, δ l ≤ ε l / 3)
    (hfree : ∀ᶠ l in atTop, (P l).OracleFree)
    (hview : ∀ᶠ l in atTop, (P l).ViewBits (t l))
    (hq : ∀ᶠ l in atTop, (P l).SrvQueries (q l))
    (hcor : ∀ᶠ l in atTop, (P l).Correct (ε l)) :
    ¬ ∀ᶠ l in atTop, (P l).Private (δ l) (q l) := by
  sorry

end PIRLB
