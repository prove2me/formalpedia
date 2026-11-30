-- Prove2me | Theorems.hex_f2.hex_fa.Thm_DirectedGlobalMincut_Sampling_integral_flow_swap_structure
-- name    : DirectedGlobalMincut.Sampling.integral_flow_swap_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:09:27.152143+00:00
-- url     : https://prove2.me/theorems/f2fadc7e-3bec-523c-9575-33bccb1b9afe
-- title:
--   Integral demand flows on $H_T$ project to swap structures: $\hat g|_E=\mathbf 1_R$
-- statement:
--   Integral demand flows on $H_T$ are swap structures.
--
--   Let $T$ be a set of tree arcs of a directed graph $G$ with root $r$, and let $\hat g$ be an integer-valued, nonnegative flow on the warm-up network $H_T$ of Section 4.1 that satisfies the demand $d$ ($-1$ at each source $s_v$, $+1$ at each sink $t_f$). Capacities are not required. Then there are a set $R$ of arcs of $G$ and a map $\sigma:T\to R$ such that
--
--   1. no arc of $R$ enters $r$, and every vertex $v\ne r$ is entered by exactly one arc of $R$;
--   2. $\sigma$ is a bijection from $T$ onto $R$ with $f\in P_T(\sigma(f))$ for every $f\in T$;
--   3. the projection is the incidence vector of $R$: $\hat g|_E=\mathbf 1_R$.
--
--   In the proof of Lemma 3.1, the flow-rounding theorem turns the fractional flow on $H'_T$ (equivalently $H_T$) into an integral demand-satisfying flow $\hat g$, and the output is $f=\hat g|_E$. This statement identifies that output exactly: $f$ is $0/1$-valued, has in-degree one at each non-root vertex, and each of its arcs replaces a distinct tree arc on its fundamental path. Together with `swap_structure_flow`, integral demand flows on $H_T$ correspond to swap structures $(R,\sigma)$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.4, proof of Lemma 3.1, p. 10: the rounded flow g-hat is integral and demand satisfying, and f = g-hat|_E; structure of integral demand flows on H_T (Section 4.1): the projection is 1_R for an arc set R with in-degree one at every non-root vertex, together with a perfect swap matching of R with T; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem integral_flow_swap_structure {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (q : Fin m → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) (hZ : ∀ a, ∃ z : ℤ, g a = z) :
    ∃ (R : Finset (Fin m)) (σ : {f // f ∈ T} → Fin m), R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ r) ∧
      (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧ Function.Injective σ ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ (∀ e ∈ R, ∃ f, σ f = e) ∧
      warmProjection G r T g = incidence R := by sorry

end DirectedGlobalMincut.Sampling
