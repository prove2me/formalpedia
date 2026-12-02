-- Prove2me | Theorems.hex_df.hex_6e.Thm_StrongWeakEq_Existence_weak_of_gamma_max
-- name    : StrongWeakEq.Existence.weak_of_gamma_max
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:17:39.158829+00:00
-- url     : https://prove2.me/theorems/df6ef630-b3f9-547f-a5e9-8fca1aea9830
-- title:
--   Theorem 3.1 (sufficiency) without the shift bound (3.3): maximal $\Gamma^{Q^*}$ implies weak equilibrium
-- statement:
--   This is the sufficiency half of the characterization of weak equilibria (Theorem 3.1), with the shift bound (3.3)–(3.5) removed.
--
--   Let $S=\{1,\dots,N\}$, let $D_i\subseteq E_i$ be the admissible rows and $\mathcal Q=\{Q: Q_i\in D_i\ \forall i\}$. Assume the standing assumptions: (2.2) $t\mapsto f(t,i,q)$ is continuous on $[0,\infty)$ for $q\in D_i$, and (2.3) for every $c>0$ there is an integrable majorant of $\sup_{i,\,q\in D_i,\,\|q\|\le c}|f(t,i,q)|$ on $[0,\infty)$. For $Q^*\in\mathcal Q$ and a row $q$ in state $i$ put
--   $$\Gamma^{Q^*}(q)=f(0,i,q)+q\cdot F(Q^*),\qquad F(Q^*)=(F(1,Q^*),\dots,F(N,Q^*)).$$
--   If
--   $$\Gamma^{Q^*}(Q_i)\le\Gamma^{Q^*}(Q^*_i)\qquad\text{for all } i\in S \text{ and } Q\in\mathcal Q,$$
--   then $Q^*$ is a weak equilibrium, i.e. for all $Q\in\mathcal Q$ and $i\in S$,
--   $$\liminf_{\varepsilon\downarrow0}\frac{F(i,Q^*)-F(i,Q\otimes_\varepsilon Q^*)}{\varepsilon}\ge0 .$$
--
--   In the paper, Theorem 3.1 assumes (3.3), which Theorem 3.3 does not assume; yet the proof of Theorem 3.3 (p. 26) concludes that a fixed point of the best-response map is a weak equilibrium "thanks to Theorem 3.1". This statement supplies exactly that step under the hypotheses of Theorem 3.3.
--
--   **Formalization Note** The liminf condition is encoded, as in `IsWeakEquilibrium`, by: for every $\eta>0$, eventually as $\varepsilon\downarrow0$ the difference quotient is at least $-\eta$. States are `Fin N`.
-- source:
--   Y.-J. Huang and Z. Zhou, Strong and Weak Equilibria for Time-Inconsistent Stochastic Control in Continuous Time, arXiv:1809.09243v3, https://arxiv.org/abs/1809.09243 , p. 7, Theorem 3.1 ('if' direction, via Lemma 3.1 (3.2), p. 6), as used in the proof of Theorem 3.3, Appendix A.4, p. 26; hypothesis (3.3) dropped

import Mathlib
import Definitions.hex_d2.hex_09.Def_StrongWeakEq_Existence_Model
namespace StrongWeakEq.Existence

/-- Theorem 3.1 ("if" half), p. 7, without the shift bound (3.3): under the standing assumptions
(2.1)–(2.3) alone, if `Γ^{Q*}(Qᵢ) ≤ Γ^{Q*}(Q*ᵢ)` for all `(i, Q) ∈ S × 𝒬`, then `Q*` is a weak
equilibrium. This is the step from a fixed point of `Φ` to a weak equilibrium in the proof of
Theorem 3.3, p. 26. -/
theorem weak_of_gamma_max {N : ℕ} (D : Fin N → Set (Fin N → ℝ))
    (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (hS : Standing D f)
    (Qs : Matrix (Fin N) (Fin N) ℝ) (hQs : Qs ∈ Controls D)
    (hΓ : ∀ i, ∀ Q ∈ Controls D, Gamma f Qs i (Q i) ≤ Gamma f Qs i (Qs i)) :
    IsWeakEquilibrium D f Qs := by sorry

end StrongWeakEq.Existence
