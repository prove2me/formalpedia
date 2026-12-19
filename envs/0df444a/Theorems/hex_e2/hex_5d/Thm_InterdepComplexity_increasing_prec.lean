-- Prove2me | Theorems.hex_e2.hex_5d.Thm_InterdepComplexity_increasing_prec
-- name    : InterdepComplexity.increasing_prec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:36:48.417268+00:00
-- url     : https://prove2.me/theorems/e25d49fe-3004-5460-906a-19aef4b00feb
-- title:
--   Increasing values, two agents: $a \prec b$ iff $a_1 \le b_1$ and $b_2 \le a_2$
-- statement:
--   For two agents with increasing value functions, the precedence relation $\prec$ is the coordinatewise product order (one coordinate reversed). This is the observation used in Section 3.4 to build the hard instances for query complexity.
--
--   Let $n=2$ and let $v_1,v_2$ be value functions on $[k]^2$ that are strictly increasing in the agent's own signal:
--
--   $$t<t' \implies v_i(t,s_{-i})<v_i(t',s_{-i})\quad\text{for every } i\in\{1,2\} \text{ and every } s_{-i}.$$
--
--   Let $\sigma$ be the signal orders induced by $v$, with $(t,t')\in\sigma_i(s_{-i})$ if and only if $v_i(t,s_{-i})<v_i(t',s_{-i})$. Let $\prec$ be the precedence relation of the constraint graph of $x_1$: $a\prec b$ when $a\neq b$ and $b$ can be reached from $a$ by one or more arcs. Then for all profiles $a=(a_1,a_2)$ and $b=(b_1,b_2)$,
--
--   $$a\prec b\iff a\neq b,\quad a_1\le b_1,\quad b_2\le a_2.$$
--
--   So when values are increasing, the graph $G(\sigma)$ of Section 3 has $s\to s'$ exactly when $s_1\ge s'_1$ and $s_2\le s'_2$. The monotone allocation rules are then the rules where $x_1$ is non-decreasing in agent 1's signal and non-increasing in agent 2's signal.
--
--   **Formalization Note.** Agents $1,2$ are `0, 1 : Fin 2`. Arcs point in the direction in which $x_1$ must not decrease, so the paper's edge $s\to s'$ in $G(\sigma)$ (Section 3.4) corresponds to $s'\prec s$ here.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Section 3.4, p. 8 (PDF 9): "for increasing value functions G(sigma) has s -> s' iff s1 >= s'1 and s2 <= s'2"

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity

theorem increasing_prec {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ)
    (hv : ∀ (i : Fin 2) (r : Others 2 k i) (t t' : Fin k), t < t' →
      v i (join i t r) < v i (join i t' r))
    (a b : Profile 2 k) :
    Prec (valueOrders v) a b ↔ a ≠ b ∧ a 0 ≤ b 0 ∧ b 1 ≤ a 1 := by sorry

end InterdepComplexity
