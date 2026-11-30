-- Prove2me | Theorems.hex_fb.hex_86.Thm_MetricTSPSublinear_alg91f_tauHat_acc
-- name    : MetricTSPSublinear.alg91f_tauHat_acc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:43:59.516059+00:00
-- url     : https://prove2.me/theorems/fb868e5f-8864-4422-ab14-4d087a62a9d5
-- title:
--   Lemma 9.1 analysis: the estimate $\widehat\tau$ is accurate (representation level)
-- statement:
--   This is the accuracy guarantee for the estimate $\widehat\tau$ (Claim 9.11 of the source), for the representation-level estimator of `MetricTSPSublinear_alg91f`.
--
--   Let $P$ be parameters satisfying `Par.Ok`, $d$ a metric on $\{0,\dots,n-1\}$ with minimum-spanning-tree weight $M\le\widehat M$, and $n\ge n_0$. Let $\iota$ be an implementation satisfying the laws `MTSPS9F.Impl.Lawful2` for $\widehat M$:
--   1. the encoded conflict graph is bipartite with at most $200n$ edges, and its cover value is $\tau$;
--   2. the potential-conflict lists satisfy the representation law (`PotRep`): every conflict of $u$ is witnessed by an element of $\mathrm{pot}(u)$, and an element of $\mathrm{pot}(u)$ whose owner is non-isolated is a real conflict.
--
--   Fix good base samples, a run stage of the base phase, and the cell randomness $\omega_c$. Over the uniform estimation randomness $\omega_e\in\Omega_E$ (peeling pivots, matching ranks, vertex samples),
--   $$
--   \Pr_{\omega_e}\Bigl[\neg\Bigl(\tfrac{\tau}{2}-\varepsilon\widehat M\;\le\;\widehat\tau\;\le\;\tau\Bigr)\Bigr]\;\le\;\tfrac1{24}.
--   $$
--
--   This is the matching-based estimate of the conflict-cover cost: $X$ is removed by peeling with random pivots, segments with more than $\mathrm{thr}$ potential conflicts outside $\widetilde X=\bigcup_{u\in I}\mathrm{pot}(u)$ are discarded, and $\widehat\tau$ estimates the size of a random greedy maximal matching on the rest by vertex sampling. It feeds the accuracy of $\widehat L$ in Lemma 9.1.
--
--   **Formalization Note** Same statement as `alg91e_tauHat_acc`, with the randomness type `MTSPS9F.ΩE`, the estimator `MTSPS9F.tauHat` and the laws `MTSPS9F.Impl.Lawful2`.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, §9.2.2, Claims 9.6–9.11, pp.38–42.

import Mathlib
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
import Definitions.hex_dd.hex_20.Def_MetricTSPSublinear_alg91be
import Definitions.hex_8c.hex_4e.Def_MetricTSPSublinear_alg91f

open scoped Classical

namespace MetricTSPSublinear

open MTSPS9E in
/-- **Accuracy of `τ̂`** (Claim 9.11) for the representation-level estimator of `Def_MetricTSPSublinear_alg91f`
(paper arXiv:2611.04283, §9.2.2): for lawful implementations, a good base sample and a run stage, with probability
`≥ 23/24` over the estimation randomness, `τ/2 − εM̂ ≤ τ̂ ≤ τ`.  Same statement as `alg91e_tauHat_acc`, with
`MTSPS9F.ΩE`, `MTSPS9F.tauHat`, `MTSPS9F.Impl.Lawful2`. -/
theorem alg91f_tauHat_acc {n : ℕ} {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ} (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d) (him : MTSPS9F.Impl.Lawful2 im Mhat) (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    prob (fun ωe : MTSPS9F.ΩE P n => ¬ (im.tau St ωc / 2 - P.ε * Mhat ≤ MTSPS9F.tauHat P d Mhat im St ωc ωe.2 ∧ MTSPS9F.tauHat P d Mhat im St ωc ωe.2 ≤ im.tau St ωc)) ≤ 1 / 24 := by sorry

end MetricTSPSublinear
