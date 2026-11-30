-- Prove2me | Theorems.hex_de.hex_ed.Thm_DirectedGlobalMincut_Sampling_arborescence_swap_iff
-- name    : DirectedGlobalMincut.Sampling.arborescence_swap_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:20:51.666582+00:00
-- url     : https://prove2.me/theorems/deed0884-1778-5afb-9f6c-cc706c77644d
-- title:
--   $T-f+e$ is an $r$-arborescence iff $\mathrm{head}(e)=\mathrm{head}(f)$ and $\mathrm{tail}(e)$ is not below $\mathrm{head}(f)$
-- statement:
--   When does a single swap keep an arborescence?
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G$, let $f\in T$ be a tree arc, and let $e\in E(G)\setminus T$. Then $(T\cup\{e\})\setminus\{f\}$ is again a spanning $r$-arborescence if and only if
--
--   1. $e$ enters the same vertex as $f$: $\mathrm{head}(e)=\mathrm{head}(f)$, and
--   2. the tail of $e$ is not a descendant of $\mathrm{head}(f)$ in $T$.
--
--   Section 4.1 of the source motivates the flow network $H_T$ by the thought experiment of building a new arborescence from $T$ by replacing a tree arc $f$ with an arc $e$, and notes that the result stays spanning exactly when $f\in P_T(e)$. This statement gives the exact directed condition for the result to remain an $r$-arborescence. It explains why the fractional swaps of $H_T$ — which only route a unit from $s_{\mathrm{head}(e)}$ through $y_e$ to $t_f$ for $f\in P_T(e)$ — yield spanning structures, not arborescences, so that Edmonds' theorem is needed afterwards. In the flow $H_T$, the arc $e$ is charged to the source of its own head, while $f$ may sit anywhere on $P_T(e)$.
--
--   **Formalization Note** "Descendant of $\mathrm{head}(f)$" is reflexive-transitive reachability from $\mathrm{head}(f)$ along arcs of $T$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.1, p. 6: 'consider the problem of attempting to construct a new arborescence from T where edge f in T is replaced by some other edge e in E. For (T u {e}) \ {f} to remain spanning, f must belong to P_T(e)'; directed counterpart: exact condition for (T u {e}) \ {f} to remain an r-arborescence; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_swap_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (e f : Fin m) (hf : f ∈ T) (he : e ∈ G.arcs) (heT : e ∉ T) :
    IsTree G r (insert e (T.erase f)) ↔
      G.head e = G.head f ∧
        ¬ Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y)
          (G.head f) (G.tail e) := by sorry

end DirectedGlobalMincut.Sampling
