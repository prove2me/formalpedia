-- Prove2me | Theorems.hex_e6.hex_cc.Thm_WaterFillingMinimax_lemma_1
-- name    : WaterFillingMinimax.lemma_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:26:24.953594+00:00
-- url     : https://prove2.me/theorems/e6cc6d7a-66f9-5068-ada7-15ac1da3feeb
-- title:
--   Lemma 1 — Algorithm 1 returns a nested sequence with $\mathrm{WF}(E)\preceq\mathrm{WF}(\tilde E)$ and $\mathrm{OPT}(E)\succeq\mathrm{OPT}(\tilde E)$
-- statement:
--   For every $E\in\mathcal E_{n,m,q}$, Algorithm 1 returns a nested sequence $\tilde E\in\mathcal E^{\mathrm{nest}}_{n,m,q}$ with $\mathrm{WF}(E)\preceq\mathrm{WF}(\tilde E)$ and $\mathrm{OPT}(\tilde E)\preceq\mathrm{OPT}(E)$.
--
--   Differences from the source:
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Lemma 1, p. 9

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Lemma 1** (Majorization Maximality of Nested Sequences; Banerjee, Deo-Campo Vuong and
Kleinberg, *Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Lemma 1, p. 9).
Given any `E ∈ E_{n,m,q}`, Algorithm 1 returns a nested sequence `Ẽ ∈ E^nest_{n,m,q}` with
`WF(E) ⪯ WF(Ẽ)` and `OPT(E) ⪰ OPT(Ẽ)`.

Formalization Note: `alg1 E` is Algorithm 1 (pruning, height order with reversed ties,
nestification). `OPT(E) ⪰ OPT(Ẽ)` is `Majorized (OPT Ẽ) (OPT E)`. -/
theorem lemma_1 {n m : ℕ} {q : ℝ} (E : Fin m → Request n) (hE : E ∈ seqClass n m q) :
    alg1 E ∈ nestClass n m q ∧ Majorized (WF E) (WF (alg1 E)) ∧
    Majorized (OPT (alg1 E)) (OPT E) := by sorry

end WaterFillingMinimax
