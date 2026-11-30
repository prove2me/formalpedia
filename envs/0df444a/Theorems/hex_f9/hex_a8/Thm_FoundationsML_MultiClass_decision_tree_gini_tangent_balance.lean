-- Prove2me | Theorems.hex_f9.hex_a8.Thm_FoundationsML_MultiClass_decision_tree_gini_tangent_balance
-- name    : FoundationsML.MultiClass.decision_tree_gini_tangent_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:34:24.025059+00:00
-- url     : https://prove2.me/theorems/f9a80274-2000-5c73-9852-de1cdad5d5eb
-- title:
--   Gini tangent lines balance iff $\tau=1/2$ (Kearns–Mansour Lemma 11)
-- statement:
--   This is Lemma 11 in the Appendix of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 14. It is one of the auxiliary results behind Lemma 4, which locates the minimizing split proportion $\tau$. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this paper.
--
--   **Setting.** Let $G(q)=4q(1-q)$ be the Gini criterion, so that $G'(q)=4-8q$. Let $q\in(0,1)$, $\gamma\neq0$ and $\tau\in(0,1)$, and set
--   $$\delta=\frac{\gamma q(1-q)}{\tau(1-\tau)}.$$
--
--   **Statement.**
--
--   1. For every real $\Delta$, the tangent line to $G$ at $q-\Delta$, evaluated at $q$, equals
--   $$G(q-\Delta)+\Delta\,G'(q-\Delta)=4q(1-q)+4\Delta^2.$$
--   This is Eqs. (53)–(56) of the source, applied with $\Delta=\tau\delta$ and $\Delta=-(1-\tau)\delta$.
--   2. The two tangent-line values agree,
--   $$G(q-\tau\delta)+\tau\delta\,G'(q-\tau\delta)=G\big(q+(1-\tau)\delta\big)-(1-\tau)\delta\,G'\big(q+(1-\tau)\delta\big),$$
--   if and only if $\tau=1/2$. This is Eq. (52) together with Eq. (57).
--
--   By Eq. (18) (see `decision_tree_split_drop_tau_derivative`), this equality is the vanishing of $\partial\Delta_G(q,\tau)/\partial\tau$. So for the Gini criterion the only critical split proportion is $\tau=1/2$, inside the interval $[0.4,0.6]$ claimed by Lemma 4.
--
--   **Formalization Note.** The source states only the direction $\tau=1/2\Rightarrow$ equality. Its derivation (57), $\tau^2=(1-\tau)^2$, also gives the converse, which is included here.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 14, Appendix, Lemma 11, Eqs. (52)-(57). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_gini_tangent_balance (γ q τ δ : ℝ) (hγ : γ ≠ 0) (hq0 : 0 < q) (hq1 : q < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hδ : δ = γ * q * (1 - q) / (τ * (1 - τ))) :
    (∀ Δ : ℝ, 4 * (q - Δ) * (1 - (q - Δ)) + Δ * (4 - 8 * (q - Δ)) = 4 * q * (1 - q) + 4 * Δ ^ 2) ∧
    (4 * (q - τ * δ) * (1 - (q - τ * δ)) + τ * δ * (4 - 8 * (q - τ * δ)) =
        4 * (q + (1 - τ) * δ) * (1 - (q + (1 - τ) * δ)) -
          (1 - τ) * δ * (4 - 8 * (q + (1 - τ) * δ)) ↔ τ = 1 / 2) := by sorry

end FoundationsML.MultiClass
