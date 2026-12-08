-- Prove2me | Theorems.hex_de.hex_2a.Thm_WeldedTreeHard_theorem_4_1
-- name    : WeldedTreeHard.theorem_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:57.753105+00:00
-- url     : https://prove2.me/theorems/de2acfdc-2017-5f84-8448-85b770f88de1
-- title:
--   Theorem 4.1 — any q-query algorithm, 1 ≤ q ≤ √N/100, finds an entrance–exit path with probability O(q⁶/N^{1/4})
-- statement:
--   There is an absolute constant $C>0$ such that for every even $n\ge16$, $N=2^n$, every welded tree $G_n$ with a proper 3-edge-coloring, every quantum algorithm $\mathcal A$ (any finite workspace, any output map) making $1\le q\le\sqrt N/100$ queries to the welded trees oracle $O^{(wt)}_\sigma$ (middle columns $[n/2,3n/2]$),
--   $$\Pr[\mathcal A\text{ outputs a path from entrance to exit}]\le C\,\frac{q^6}{N^{1/4}},$$
--   both for $\sigma\sim D_{sing}$ (welded edges forming one cycle) and for $\sigma\sim D_{prod}$.
--
--   Differences from the source:
--   - reading: O(q^6/N^{1/4}) → one absolute constant C > 0 chosen before n, the instance, q (or t, m), the algorithm, its workspace and its output map; reason: the standard meaning of O(·); the proof uses only absolute constants (planning brief, standing assumption)
--   - generalization: the glued trees oracle with σ ∼ D_sing (p. 3, Section 4.4) → the bound under σ ∼ D_sing and under σ ∼ D_prod; reason: the proof establishes both (Theorem 3.10, Lemmas 4.5, 4.14, Theorem 4.29 for D_prod; Lemma 4.30 transfers to D_sing); the D_sing clause is the paper's statement
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - generalization: "A outputs a path from entrance to exit" (labels pairwise distinct) → the published entrance–exit walk event (m ≥ 1, l_0 = 0, F(l_{i−1}, α_i) = l_i ≠ l_{i−1}, l_m the exit label); reason: every path is such a walk, so the bound for the larger event implies the bound for paths
--   - encoding: labels l ∈ [0, M] in the query registers and the answer l' ⊕ F(l, α) → (2n+1)-bit strings (published oracleFn/QReg); strings encoding a number > M are answered by the identity; reason: the XOR needs a bit-string encoding; on labels in [0, M] the oracle is unchanged
--   - encoding: the algorithm outputs x_path → an output map from the final measurement outcome to the list of steps (α_i, l_i); reason: every classical read-out of the measured outcome is such a map
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Theorem 4.1, p. 24

import Mathlib
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Theorem 4.1** (Miloschewsky–Podder, arXiv:2609.20651v1, Theorem 4.1, p. 24). Assume that `n ≥ 16` is
even. For any quantum algorithm `A` which makes `1 ≤ q ≤ √N/100` queries to the glued trees oracle,
`Pr[A outputs a path from entrance to exit] = O(q^6/N^{1/4})`, `N = 2^n`.

**Formalization Note.** `O(·)` is one absolute constant `C > 0`, chosen before `n`, the welded tree, its
coloring, `q`, the algorithm, its workspace and its output map. The welded tree `G_n` with its proper
3-edge-coloring is any valid published `WeldedInstance` (the paper fixes one); the oracle is the
published `O^{(wt)}_σ` at `l = n/2` (middle columns `[n/2, 3n/2]`). The bound is stated for
`σ ∼ D_sing` (the published `successProb`, "the glued trees oracle" of the paper) and for
`σ ∼ D_prod`. Success is the published entrance–exit walk event (`m ≥ 1`, `l_0 = 0`, consecutive
answers `F^{(wt)}_σ(l_{i−1}, α_i) = l_i ≠ l_{i−1}`, last label the exit's), which contains the paper's
path event. -/
theorem theorem_4_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Even n → 16 ≤ n →
      ∀ G : WeldedInstance n, G.IsValid →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (q : ℕ), 1 ≤ q →
        (q : ℝ) ≤ Real.sqrt (2 ^ n) / 100 →
      ∀ (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
        (out : ((Qubits (2 * n + 1) × Fin 3) × Qubits (2 * n + 1)) × W → List (Fin 3 × Qubits (2 * n + 1))),
        G.successProb (n / 2) A out ≤ C * (q : ℝ) ^ 6 / (2 ^ n : ℝ) ^ ((1 : ℝ) / 4) ∧
        G.probOver (n / 2) (G.prodSupport (n / 2)) A
            (fun σ z => G.IsEntranceExitWalk (n / 2) σ (out z)) ≤
          C * (q : ℝ) ^ 6 / (2 ^ n : ℝ) ^ ((1 : ℝ) / 4) := by sorry

end WeldedTreeHard
