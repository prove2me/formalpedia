-- Prove2me | Theorems.hex_f8.hex_10.Thm_MetricTSPSublinear_claim_8_9
-- name    : MetricTSPSublinear.claim_8_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:09:06.044276+00:00
-- url     : https://prove2.me/theorems/f810dbe9-7c39-5313-894f-da6e763148e4
-- title:
--   Claim 8.9: surviving hanging parts attach inside the cell
-- statement:
--   **Claim 8.9** of Azarmehr–Behnezhad: every surviving hanging part of an undamaged regular cell $P$ attaches inside the image of $P$ in the aligned core $C^*$. Stated quantitatively along the interval of the cell.
--
--   **Setting.** The interval of $P$ consists of spine edges $1,\dots,L$ between the ports $p_1$ (position $0$) and $p_2$ (position $L$). Edge $i$ has core weight $a_i$ and aligned weight $b_i$, with $0\le b_i\le a_i$. Write
--   $$A(i)=\sum_{z=1}^{i}a_z,\qquad B(i)=\sum_{z=1}^{i}b_z$$
--   for the core and aligned distances from $p_1$ to position $i$. The two guard segments are the positions up to $g_1$ and from $g_2$ on. Each has core length at most $6r$:
--   $$A(g_1)\le 6r,\qquad A(L)-A(g_2)\le 6r.$$
--   The cell is *undamaged*: each guard segment retains aligned weight at least $3r$,
--   $$B(g_1)\ge 3r,\qquad B(L)-B(g_2)\ge 3r.$$
--
--   **Claim.** Let $v$ be an unguarded vertex whose image $q_v$ sits at position $p_v$, i.e. $q_v$ is at core distance more than $6r$ from both ports: $A(p_v)>6r$ and $A(L)-A(p_v)>6r$. Let its attachment point $q_x$ sit at position $a_v$ with $|B(a_v)-B(p_v)|\le r$ (alignment and height bound: $d_{C^*}(q_v,q_x)\le d_{T^*}(v,x)\le r$). Then:
--
--   1. $q_v$ lies strictly between the guard segments: $g_1<p_v<g_2$;
--   2. $q_v$ is at aligned distance at least $3r$ from both ports: $B(p_v)\ge 3r$ and $B(L)-B(p_v)\ge 3r$;
--   3. the attachment point is at aligned distance at least $2r$ from both ports: $B(a_v)\ge 2r$ and $B(L)-B(a_v)\ge 2r$. In particular $q_x$ lies inside the image of $P$ in $C^*$.
--
--   This is the first step of the proof of Lemma 8.8: it lets the surviving hanging subtrees be glued onto the aligned interval of the cell without violating the port constraints (9).
--
--   **Formalization Note** Positions on the interval are natural numbers and $A$, $B$ are the prefix sums `MTSPRC.ps a`, `MTSPRC.ps b` from the published definition module `MTSPR_MATH2`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.2, Claim 8.9 and its proof (p.28)

import Mathlib
import Definitions.hex_79.hex_dc.Def_MTSPR_MATH2

open scoped Classical

namespace MetricTSPSublinear

theorem claim_8_9 {N : ℕ} (L : ℕ) (b : Fin (N + 1) → ℝ) (g₁ g₂ : ℕ) (hb0 : ∀ z, 0 ≤ b z)
    (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z) (r : ℝ)
    (hlen₁ : MTSPRC.ps a g₁ ≤ 6 * r) (hlen₂ : MTSPRC.ps a L - MTSPRC.ps a g₂ ≤ 6 * r)
    (hund₁ : 3 * r ≤ MTSPRC.ps b g₁) (hund₂ : 3 * r ≤ MTSPRC.ps b L - MTSPRC.ps b g₂) (pv av : ℕ)
    (hfar : ¬ (MTSPRC.ps a pv ≤ 6 * r ∨ MTSPRC.ps a L - MTSPRC.ps a pv ≤ 6 * r))
    (halign : |MTSPRC.ps b av - MTSPRC.ps b pv| ≤ r) :
    g₁ < pv ∧ pv < g₂ ∧ 3 * r ≤ MTSPRC.ps b pv ∧ 3 * r ≤ MTSPRC.ps b L - MTSPRC.ps b pv ∧
      2 * r ≤ MTSPRC.ps b av ∧ 2 * r ≤ MTSPRC.ps b L - MTSPRC.ps b av := by sorry

end MetricTSPSublinear
