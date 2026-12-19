-- Prove2me | Theorems.hex_ee.hex_92.Thm_RobustTechReg_lt_mem_stopSigma
-- name    : RobustTechReg.lt_mem_stopSigma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:41:46.752614+00:00
-- url     : https://prove2.me/theorems/ee92df32-1dc1-5a50-9524-7dea22374237
-- title:
--   $\{\tau<s\}\in G_\tau$ for stopping levels
-- statement:
--   **The event $\{\tau<s\}$ is known at $\tau$.**
--
--   Let $G$ be a filtration indexed by a technology space $L$, finite or a continuum. Let $\tau$ and $s$ be $G$-stopping levels. Then
--   $$\{\tau<s\}\in G_\tau ,$$
--   where $G_\tau=\{A\in G_{\bar L}:\ A\cap\{\tau\le l\}\in G_l\ \text{for all } l\in L\}$ is the information available at the stopping level $\tau$.
--
--   The paper uses this when conditioning on $G_{\bar\ell}$ in Lemma 4 (necessity of the limit). There the event $\{s>\bar\ell\}$ that a stopping level continues past the hard limit must be $G_{\bar\ell}$-measurable for the conditional expectation $\mathbb E[\varphi_s\mid G_{\bar\ell}]$ on it to be meaningful. No right-continuity is needed.
--
--   **Formalization Note** `stopSigma G τ` is the platform's $G_\tau$. The proof writes $\{\tau<s\}\cap\{\tau\le i\}$ as a countable union over a right-dense countable set of levels.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix, Lemma 4 (necessity of the limit), pp. 55-57: E[φ_s | G_ℓbar] on {s > ℓbar}.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace RobustTechReg
theorem lt_mem_stopSigma {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (τ s : Ω → L.Lvl)
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω < s ω} := by sorry
end RobustTechReg
