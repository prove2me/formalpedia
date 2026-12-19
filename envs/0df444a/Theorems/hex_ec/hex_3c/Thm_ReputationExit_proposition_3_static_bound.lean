-- Prove2me | Theorems.hex_ec.hex_3c.Thm_ReputationExit_proposition_3_static_bound
-- name    : ReputationExit.proposition_3_static_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:04:30.087202+00:00
-- url     : https://prove2.me/theorems/ec3ce5a8-01f1-5129-ae74-9b4bead2d36d
-- title:
--   Proposition 3 proof: low static survival bounds $\bar V_0 \le \rho\bar v/(1-\rho)$
-- statement:
--   This is a step of the **proof of Proposition 3** (Anti-Commitment) in Luo, *Reputation in the Shadow of Exit* (Appendix, p. 28). In the construction, the survival probability equals $\rho$ on every static Nash response to the action $0$, and the source notes: "$\bar V_0\le\frac{\rho\bar v}{1-\rho}$; as $\rho$ vanishes so must $\bar V_0$."
--
--   Work in the reduced environment, where a short-run response $r$ to the long-run action $c$ has survival probability $f(r,c)$ and expected flow payoff $\mathrm{pay}(r,c)=\mathbb E[f\,v]$. Recall
--   $$\bar V_0=\sup_{r\in N(0)}\frac{\mathrm{pay}(r,0)}{1-f(r,0)}.$$
--   Let $0\le\rho<1$ and $\bar v\ge0$. Suppose that every static Nash response $r\in N(0)$ satisfies:
--
--   1. $0\le f(r,0)\le\rho$;
--   2. $\mathrm{pay}(r,0)\le f(r,0)\,\bar v$ (stage payoffs are bounded by $\bar v$).
--
--   Then
--   $$\bar V_0\le\frac{\rho\,\bar v}{1-\rho}.$$
--
--   In particular $\bar V_0\to0$ as $\rho\to0$. This is what lets the construction make $V_*-\bar V_0$ as large as needed.
--
--   **Formalization Note.** $\bar V_0$ is the model's `upperStatic` at $\delta=1$, defined as a real supremum. Lean's `sSup` of an empty set is $0$, which also satisfies the bound.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Proposition 3, pp. 28-29

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, proof of Proposition 3, p. 28: "Note that V̄0 ≤ ρ v̄/(1-ρ); as ρ vanishes so must V̄0". -/
theorem proposition_3_static_bound {R Y : Type*} (E : Env R Y) (ρ vbar : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hv : 0 ≤ vbar)
    (hs : ∀ r ∈ E.resp (PMF.pure E.zero), 0 ≤ E.surv r E.zero ∧ E.surv r E.zero ≤ ρ)
    (hpay : ∀ r ∈ E.resp (PMF.pure E.zero), E.pay r E.zero ≤ E.surv r E.zero * vbar) :
    E.upperStatic 1 ≤ ρ * vbar / (1 - ρ) := by sorry

end ReputationExit
