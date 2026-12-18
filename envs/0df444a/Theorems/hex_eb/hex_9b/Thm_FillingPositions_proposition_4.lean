-- Prove2me | Theorems.hex_eb.hex_9b.Thm_FillingPositions_proposition_4
-- name    : FillingPositions.proposition_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:25:38.458667+00:00
-- url     : https://prove2.me/theorems/eb9b5e05-48c9-5e0e-9160-241a68c160d7
-- title:
--   Proposition 4 — IC_{N−1,j} and the non-local upward IC constraints are redundant
-- statement:
--   (a) For every mechanism, $\mathrm{IC}_{N-1,j}$ holds for all $j$. (b) Every nonnegative, ex-post IR mechanism that satisfies $\mathrm{IC}_{i,j}$ for all $i\le N-2$ and $j\le i+1$ (all downward and local upward constraints) satisfies $\mathrm{IC}_{i,j}$ for all $j\ge i+2$.
--
--   Differences from the source:
--   - reading: the listed IC constraints are redundant → (a) IC_{N−1,j} holds for every mechanism; (b) the non-local upward IC_{i,j}, j ≥ i+2, are implied by the remaining constraints; reason: 'redundant' means implied by the other constraints of the problem
--   - generalization: implied by all remaining constraints of the designer's problem → implied by nonnegativity, ex-post IR and the remaining IC constraints only (no Position- or Agent-Feasibility, no f, g or D); reason: the proof uses only these; with more hypotheses the statement specializes
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1} → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i); reason: Lean convention
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 4, p. 21

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model

namespace FillingPositions

/-- **Proposition 4** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 4, p. 21). The incentive constraints `IC_{N−1,j}`
(`j = 0, …, N−2`) and the non-local upward constraints `IC_{i,j}` (`j = i+2, …, N−1`) are
redundant.

**Formalization Note.** "Redundant" is stated as: (a) `IC_{N−1,j}` holds for every mechanism;
(b) every nonnegative, ex-post IR mechanism satisfying the remaining IC constraints
(`IC_{i,j}` for `i ≤ N−2` and `j ≤ i+1`: all downward and the local upward ones) satisfies
`IC_{i,j}` for all `j ≥ i+2`. Position- and Agent-Feasibility are not needed, so (b) assumes
fewer of the remaining constraints than the paper's reading would allow. -/
theorem proposition_4 {N : ℕ} (hN : 2 ≤ N) (a : Mechanism N) :
    (∀ j : Fin N, IsIC a ⟨N - 1, by omega⟩ j) ∧
    ((∀ i k, 0 ≤ a i k) → IsExPostIR a →
      (∀ i j : Fin N, (i : ℕ) + 2 ≤ N → (j : ℕ) ≤ (i : ℕ) + 1 → IsIC a i j) →
      ∀ i j : Fin N, (i : ℕ) + 2 ≤ (j : ℕ) → IsIC a i j) := by sorry

end FillingPositions
