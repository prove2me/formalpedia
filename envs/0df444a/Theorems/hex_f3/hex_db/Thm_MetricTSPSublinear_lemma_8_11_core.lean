-- Prove2me | Theorems.hex_f3.hex_db.Thm_MetricTSPSublinear_lemma_8_11_core
-- name    : MetricTSPSublinear.lemma_8_11_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:57:45.090045+00:00
-- url     : https://prove2.me/theorems/f3db1505-28af-40b5-8fe1-80a0ee9d6690
-- title:
--   Lemma 8.11 (deterministic core): $A-2\tau\ge w_T(T\setminus H)-8D_U-A_H/\lambda-n\sigma$
-- statement:
--   The deterministic core of **Lemma 8.11** of Azarmehr–Behnezhad: the optimal fragment shortenings of the contracted cells, after merging, keep almost all of the MST weight outside $H$ (paper p.32, the displayed inequality preceding the expectation step).
--
--   **Setting.**
--
--   1. *Tree.* $T$ is a rooted tree on $\{0,\dots,n-1\}$ (the MST), the edge $\{x,\mathrm{par}(x)\}$ is named by its lower endpoint $x$, and $w_T(x)=d(x,\mathrm{par}(x))$ for a symmetric distance $d$.
--   2. *Dominated shortening.* Fix $\sigma>0$. The shortening $U=\sigma m$ satisfies $\sigma m(x)\le w_T(x)$ and $\sigma\,d_m(u,v)\le d(u,v)$. Write $D_U=\sum_{x\neq\mathrm{root}}\big(w_T(x)-\sigma m(x)\big)$.
--   3. *Fragments and $H$.* The fragments $F_j$ are pairwise disjoint subtrees with top vertices $o_j$. $H$ is an upward-closed edge set, every edge outside $H$ lies inside a fragment, and the path from any exit point $\mathrm{par}(z)\in F_j$ ($z\notin F_j$) up to $o_j$ lies in $H$. Every $v\in F_j$ is within $U$-distance $r$ of some $a\in F_j$ whose path to $o_j$ lies in $H$.
--   4. *Admissible shortenings* (paper (10)). For $\lambda\ge1$, a shortening $t$ of fragment $F$ with root $o$ is supported on the fragment's edges, satisfies $0\le t(x)\le w_T(x)$, and obeys $d_t(u,v)\le d(u,v)$ for $u,v\in F$, $d_t(v,o)\le d(v,x)$ for $v\in F$ and $x\notin F$, and $d_t(v,o)\le\lambda r$. Each $t_j$ is an admissible shortening of $F_j$ of maximum total weight.
--   5. *Discretization and cover cost.* Let $N_j(x)=\lfloor t_j(x)/\sigma\rfloor$. Let $A=\sum_j\sum_x\sigma N_j(x)$ and $A_H=\sum_j\sum_{x\in H}\sigma N_j(x)$. Let $\tau$ be $\sigma$ times the minimum weight of a fractional vertex cover of the segment conflict graph of the $N_j$ (paper (11)).
--
--   **Lemma.**
--   $$A-2\tau\;\ge\; w_T(T\setminus H)\;-\;8D_U\;-\;\frac{A_H}{\lambda}\;-\;(n-1)\,\sigma .$$
--
--   This is the inequality the paper obtains by subtracting twice the cover bound of Claim 8.14 from the local-weight bound of Claim 8.13. Taking expectations over the random cell decomposition and applying Claim 8.12 then yields Lemma 8.11.
--
--   **Formalization Note** The objects are those of the published definition modules `MTSPR_MATH1`/`MTSPR_MATH2`: `MTSP814.RTree` (parent-pointer tree), `MTSP811.AdmissibleR` (constraints (10) in vertex-indexed form), `MTSP811.discretize` (rounding to multiples of $\sigma$) and `MTSP811.tau` (minimum fractional cover cost). The term $(n-1)\sigma$ is the rounding loss; the paper writes $n\sigma$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.2, Lemma 8.11 (p.31) and its proof on p.32: sum over contracted cells of (A_P - 2 tau_P) >= w_T(T \ H) - 8 D_U - A_H/lambda - n sigma

import Mathlib
import Definitions.hex_79.hex_dc.Def_MTSPR_MATH2

open scoped Classical

namespace MetricTSPSublinear

theorem lemma_8_11_core {n : ℕ} {ι : Type} [Fintype ι] (T : MTSP814.RTree (Fin n)) (d : Fin n → Fin n → ℝ)
    (hsymm : ∀ u v, d u v = d v u)
    (σ : ℝ) (hσ : 0 < σ) (m : Fin n → ℕ)
    (hUw : ∀ x, x ≠ T.root → σ * m x ≤ d x (T.par x))
    (hUd : ∀ u v, σ * (T.dist m u v : ℝ) ≤ d u v)
    (F : ι → Finset (Fin n)) (hF : Pairwise fun i j => Disjoint (F i) (F j)) (o : ι → Fin n)
    (ho : ∀ j, o j ∈ F j) (hFpar : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x ∈ F j)
    (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x)
    (H : Finset (Fin n)) (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H)
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hH2 : ∀ j z, z ∉ F j → T.par z ∈ F j → T.up (o j) (T.par z) ⊆ H)
    (lam r : ℝ) (hlam : 1 ≤ lam)
    (hH3 : ∀ j, ∀ v ∈ F j, ∃ a ∈ F j, T.up (o j) a ⊆ H ∧ σ * (T.dist m v a : ℝ) ≤ r)
    (t : ι → Fin n → ℝ) (ht : ∀ j, MTSP811.AdmissibleR T d (F j) (o j) lam r (t j))
    (hopt : ∀ j t', MTSP811.AdmissibleR T d (F j) (o j) lam r t' →
      ∑ x ∈ Finset.univ.erase T.root, t' x ≤ ∑ x ∈ Finset.univ.erase T.root, t j x) :
    ∑ x ∈ (Finset.univ.erase T.root) \ H, d x (T.par x)
        - 8 * ∑ x ∈ Finset.univ.erase T.root, (d x (T.par x) - σ * m x)
        - (∑ j, ∑ x ∈ H, σ * (MTSP811.discretize σ (t j) x : ℝ)) / lam
        - ((n - 1 : ℕ) : ℝ) * σ
      ≤ ∑ j, ∑ x, σ * (MTSP811.discretize σ (t j) x : ℝ)
        - 2 * MTSP811.tau T d σ F o (fun j => MTSP811.discretize σ (t j)) := by sorry

end MetricTSPSublinear
