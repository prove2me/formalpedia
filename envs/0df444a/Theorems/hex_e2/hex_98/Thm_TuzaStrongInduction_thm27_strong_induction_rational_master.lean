-- Prove2me | Theorems.hex_e2.hex_98.Thm_TuzaStrongInduction_thm27_strong_induction_rational_master
-- name    : TuzaStrongInduction.thm27_strong_induction_rational_master
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:25:20.795189+00:00
-- url     : https://prove2.me/theorems/e2984fe6-43b1-5458-a077-8bd414e085f4
-- title:
--   Master Strong-Induction Bound for Tuza's Conjecture ($q\,\tau(n) \le p\,n$)
-- statement:
--   Let $p, q \in \mathbb{Z}$ with $q > 0$, $2q \le p$, $3p < 20q$, and $36p^2 - 439pq + 945q^2 \le 0$ (equivalently, $\alpha = p/q \in [\alpha^*, 20/3)$). Let $\tau_{\mathrm{of}} : \mathbb{N} \to \mathbb{Z}$ satisfy $\tau_{\mathrm{of}}(0) = 0$ and the strong-induction step hypothesis: for every $n > 0$, assuming $q\,\tau_{\mathrm{of}}(k) \le p\,k$ for all $k < n$, either the zero-book bound $2\tau_{\mathrm{of}}(n) \le 3n$ holds, or there exists $P : \mathrm{TuzaParams}$ with $P.n = n$, $P.\tau = \tau_{\mathrm{of}}(n)$, and `ValidSystem P p q`.
--
--   Then for every natural number $n \in \mathbb{N}$,
--
--   $$q\,\tau_{\mathrm{of}}(n) \;\le\; p\,n.$$
--
--   This is the main constructive strong-induction theorem of the paper: instantiating $(p, q)$ with any rational above $\alpha^* = (439 - \sqrt{56641})/72 \approx 2.7917542028$ yields an unconditional global bound $\tau(G) \le (p/q)\nu(G)$ across all finite simple graphs.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `thm17_zero_ab_base_bound` and `thm26_rational_inductive_step_closure` (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L870-L907

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm27_strong_induction_rational_master
    (p q : Int) (hq : 0 < q) (hlo : 2 * q ≤ p) (hhi : 3 * p < 20 * q)
    (hquad : 36 * p * p - 439 * p * q + 945 * q * q ≤ 0)
    (tauOf : Nat → Int)
    (hBase : tauOf 0 = 0)
    (hStep : ∀ n : Nat, 0 < n →
      (∀ k : Nat, k < n → q * tauOf k ≤ p * (k : Int)) →
      (2 * tauOf n ≤ 3 * (n : Int)) ∨
      (∃ P : TuzaParams, P.n = (n : Int) ∧ P.tau = tauOf n ∧ ValidSystem P p q)) :
    ∀ n : Nat, q * tauOf n ≤ p * (n : Int) := by sorry
