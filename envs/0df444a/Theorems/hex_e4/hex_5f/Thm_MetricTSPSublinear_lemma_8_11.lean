-- Prove2me | Theorems.hex_e4.hex_5f.Thm_MetricTSPSublinear_lemma_8_11
-- name    : MetricTSPSublinear.lemma_8_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:28.140057+00:00
-- url     : https://prove2.me/theorems/e45f5cb8-c806-570f-8b4d-323af1a59461
-- title:
--   Lemma 8.11: contracted-cell solutions
-- statement:
--   **Lemma 8.11** of Azarmehr–Behnezhad, in the strengthened form with $A_P-2\tau_P$: the contracted-cell solutions recover the hanging weight of the contracted cells up to small losses,
--   $$
--   \mathbb E\Big[\sum_{P\text{ contracted}}\big(A_P-2\tau_P\big)\Big]\;\ge\;\mathbb E\Big[\sum_{P\text{ contracted}}R_P\Big]-8\big(M-w(T^*)\big)-\frac{M}{\lambda}-9n\sigma-3nr\Big(\frac{6\lambda r}{\ell}+\delta\Big),
--   $$
--   where $M$ is the MST weight. The last term is the paper's $o(M)$, coming from Claim 8.12. The hypotheses are that each $t_\omega(F)$ is an optimal admissible shortening of the cell fragment $F$.
--
--   **Setting** (Section 8 of the paper, in the discrete model of the definition module `MTSPR_MATH3`). $T$ is the minimum spanning tree of the $n$-point metric $d$, rooted at a terminal; its edges are identified with their lower endpoints. $C$ is the computed core: a weighted tree on the nodes of the (subdivided) core, with a non-expansive map $q$ from points to core nodes. $T^*$ is the shortening of $T$ given by Lemma 5.5, with edge weights $w_{T^*}\ge0$, and $C^*\le C$ is the aligned core. An edge of $T$ is *hanging* if it is not in the hull of the core; every point $v$ has an attachment point $\mathrm{att}(v)$ on the hull, at hanging depth at most $r$. Each decomposition $\Delta$ partitions $C$ into cells $P$, separated by ports. A hanging edge is *crossing* if its endpoints lie in different cells.
--
--   **Quantities.** For a cell $P$:
--
--   1. $R_P$ is the $T^*$-weight of the hanging edges of $P$ that are not zeroed by the crossing modification (paths from crossing edges to their attachment points).
--   2. $G_P$ is the part of $R_P$ zeroed by the guard modification. For a regular cell this covers the paths of points within $6r$ of a port; for a contracted cell, the paths of points within $\lambda r$ of a port and their incident hanging edges.
--   3. $m_P$ is the weight of a minimum port-rooted spanning forest of the points of $P$.
--
--   A cell is *contracted* if it is a buffer cell, has at least $n^a$ points, or has $m_P>Q\ell$; otherwise it is *regular*. A regular cell is *damaged* if a guard segment at one of its ports (the edges within $6r$ of the port) keeps $C^*$-weight less than $3r$.
--
--   **Randomness.** The random decomposition $\Delta_\omega$, $\omega$ uniform in a finite set $\Omega$, satisfies the port-density interface (`PortDensity`). The expected number of ports on a fixed core path of length $L$ is at most $3L/\ell+\delta$, and the expected number within distance $\rho<\ell/2$ of a fixed node is at most $6\rho/\ell+\delta$. $\mathbb E$ denotes the average over $\omega$. The standing assumptions (`ParOK`) are $\ell,Q,n^a,\sigma>0$, $\lambda\ge1$, $\delta\ge0$, $12r<\ell$, $2\lambda r<\ell$, and mesh $\mu<3r$.
--
--   **Contracted cells.** $F_{\mathrm{root}}$ is the rooted minimum spanning forest of Section 5 (structure `Frags`). Its restriction to the unguarded points of contracted cells, outside $F_{\mathrm{split}}$, splits into *cell fragments* $F$, each with a root $o_F$. A shortening $t$ of a fragment is *admissible* (constraints (10)) if:
--
--   1. it is supported on the fragment edges, with $0\le t\le w_T$;
--   2. it is dominated by $d$ inside $F$;
--   3. it satisfies $d_t(v,o_F)\le d(v,x)$ for $v\in F$ and $x\notin F$;
--   4. every vertex has depth $d_t(v,o_F)\le\lambda r$.
--
--   $A_P$ is the total weight of the optimal admissible shortenings of the fragments of $P$, discretized to multiples of $\sigma$. $\tau_P$ is $\sigma$ times the minimum fractional vertex cover of the segment conflict graph (11) of these fragments.
--
--   The paper states the bound for $A_P-\tau_P$ and remarks that it also holds for $A_P-2\tau_P$, which is the form proved here. It is the contracted-cell half of the proof of Lemma 8.1.
--
--   **Formalization Note** The structures `Inst`, `Core`, `Cmp`, `CellDec`, `Frags`, `Par`, `ParOK`, `PortDensity` and the quantities `RP`, `wP`, `wBP`, `AP`, `tauP`, `Lobj`, `cDam`, `errBudget` are those of the published definition module `MTSPR_MATH3` (namespace `MTSPS8`); admissibility (10) is `MTSP811.AdmissibleR`. The expectation is `MTSPS8.avg`, the average over the finite sample space.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.2, Lemma 8.11 and its proof (pp.29-33)

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

namespace MetricTSPSublinear

theorem lemma_8_11 {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (Fr : MTSPS8.Frags I Co) (pr : MTSPS8.Par) {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (dec : Ω → MTSPS8.CellDec Co) {δ βbuf κ : ℝ} (hPD : MTSPS8.PortDensity Co dec pr.ℓ δ βbuf κ)
    (hok : MTSPS8.ParOK Co pr δ) (t : ∀ ω, (dec ω).FIdx Fr pr → Fin n → ℝ)
    (ht : ∀ ω j, MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r (t ω j))
    (hopt : ∀ ω j t', MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase I.T.root, t' x ≤ ∑ x ∈ Finset.univ.erase I.T.root, t ω j x) :
    MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).RP Cm P) -
        8 * (I.M - Cm.wTot) - I.M / pr.lam - 9 * n * pr.σ -
        3 * n * Co.r * (6 * pr.lam * Co.r / pr.ℓ + δ) ≤
      MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
        ((dec ω).AP Fr pr (t ω) P - 2 * (dec ω).tauP Fr pr (t ω) P)) := by
  sorry

end MetricTSPSublinear
