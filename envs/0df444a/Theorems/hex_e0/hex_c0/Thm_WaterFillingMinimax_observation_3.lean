-- Prove2me | Theorems.hex_e0.hex_c0.Thm_WaterFillingMinimax_observation_3
-- name    : WaterFillingMinimax.observation_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:36:05.654578+00:00
-- url     : https://prove2.me/theorems/e0c09d6e-f332-50a7-af14-70903c90da38
-- title:
--   Observation 3 — on a nested sequence with sorted last neighbours, $\mathrm{WF}(E)=Hz$
-- statement:
--   Let $E\in\mathcal E^{\mathrm{nest}}_{n,m,q}$ and suppose the last online neighbours satisfy $\mu_1\le\cdots\le\mu_n$, where $\mu_i=\max(\Gamma_i(E)\cup\{0\})$. Let $z(i)=\sum_{t\in\Gamma_i(E)\setminus\Gamma_{i-1}(E)}q_t$, with $\Gamma_0(E)=\emptyset$, and $H(i,j)=\mathbf 1\{i\ge j\}/(n-j+1)$. Then $\mathrm{WF}(E)=Hz$.
--
--   Differences from the source:
--   - generalization: μ_i = max(Γ_i(E)) (presupposes every offline node has a neighbour) → μ_i = max(Γ_i(E) ∪ {0}) (lastNbr), isolated nodes allowed; reason: isolated nodes have μ_i = 0, come first in the order, and get WF(E)(i) = 0 = (Hz)(i); specializes to the source when every Γ_i ≠ ∅
--   - encoding: H(i, j) = 1{i ≥ j}/(n − j + 1) (1-based) → harmonicMatrix n i j = if j ≤ i then 1/(n − j) else 0 (0-based); reason: index shift; same matrix
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Observation 3, p. 20

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Observation 3** (water-filling Transform `H`; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Observation 3, p. 20).
Let `E ∈ E_{n,m,q}` be nested and assume the latest online neighbours satisfy `μ_1 ≤ ⋯ ≤ μ_n`.
With `z(i) = Σ_{t ∈ Γ_i(E) \ Γ_{i-1}(E)} q_t` (`Γ_0(E) = ∅`), the water-filling allocation is
`WF(E) = H z`, where `H(i, j) = 1{i ≥ j}/(n - j + 1)`.

Formalization Note: `μ_i` is `lastNbr E i = max(Γ_i(E) ∪ {0})` (1-based), so an offline node
without neighbours is allowed and has `μ_i = 0` (generalization: the printed `max(Γ_i(E))`
presupposes `Γ_i(E) ≠ ∅`; isolated nodes come first in the order and get `0 = (Hz)(i)`).
`H` is `harmonicMatrix n` with 0-based indices (`1{j ≤ i}/(n - j)`). -/
theorem observation_3 {n m : ℕ} {q : ℝ} (E : Fin m → Request n) (hE : E ∈ nestClass n m q)
    (hmono : Monotone (lastNbr E)) :
    WF E = (harmonicMatrix n).mulVec (zVec E) := by sorry

end WaterFillingMinimax
