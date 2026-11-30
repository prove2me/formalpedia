-- Prove2me | Theorems.hex_fd.hex_b9.Thm_MetricTSPSublinear_discretize_admissible
-- name    : MetricTSPSublinear.discretize_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:10:31.173317+00:00
-- url     : https://prove2.me/theorems/fdb91797-0237-54d2-a0b3-e7336ca8d4dc
-- title:
--   Rounding a shortening down to multiples of $\sigma$ preserves (10)
-- statement:
--   The discretization step of Section 7.1.2 of Azarmehr–Behnezhad: "Note that since the weights are being rounded down, the discretized trees still satisfy (10)."
--
--   **Setting.** The MST $T$ is a rooted tree on $n$ points, and an edge $\{x,\mathrm{par}(x)\}$ is identified with its lower endpoint $x\neq\mathrm{root}$. Let $F$ be a cell fragment with root $o$. A shortening $t$ assigns a weight $t(x)$ to each edge, and $d_t(u,v)$ is the $t$-weight of the tree path between $u$ and $v$. The shortening is *admissible* (constraints (10)) if:
--
--   1. it is supported on the edges of $F$, i.e. $t(x)=0$ for $x\notin F\setminus\{o\}$;
--   2. $0\le t(x)\le d(x,\mathrm{par}(x))=w_T(x)$ for every edge;
--   3. $d_t(u,v)\le d(u,v)$ for $u,v\in F$;
--   4. $d_t(v,o)\le d(v,x)$ for $v\in F$ and $x\notin F$;
--   5. $d_t(v,o)\le\lambda r$ for $v\in F$.
--
--   The discretization at scale $\sigma>0$ replaces each weight by the largest multiple of $\sigma$ below it:
--   $$
--   t^{\sigma}(x)=\sigma\Big\lfloor\frac{t(x)}{\sigma}\Big\rfloor .
--   $$
--
--   **Claim.** If $t$ satisfies (10), then so does $t^\sigma$.
--
--   This is what makes the discretized shortenings, which are the vertices of the conflict graph $\Gamma_P$, valid inputs to the construction of the local solution $t_P$ (Claim 7.1).
--
--   **Formalization Note** Admissibility is `MTSP811.AdmissibleR` and the segment count $\lfloor t(x)/\sigma\rfloor$ is `MTSP811.discretize`, both from the published definition module `MTSPR_MATH3`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 7.1.2, constraints (10) and the discretization remark (p.23)

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

namespace MetricTSPSublinear

theorem discretize_admissible {n : ℕ} (T : MTSP814.RTree (Fin n)) (d : Fin n → Fin n → ℝ) (F : Finset (Fin n))
    (o : Fin n) (lam r σ : ℝ) (hσ : 0 < σ) (t : Fin n → ℝ)
    (ht : MTSP811.AdmissibleR T d F o lam r t) :
    MTSP811.AdmissibleR T d F o lam r (fun x => σ * (MTSP811.discretize σ t x : ℝ)) := by sorry

end MetricTSPSublinear
