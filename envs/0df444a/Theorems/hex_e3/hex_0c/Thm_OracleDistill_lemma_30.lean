-- Prove2me | Theorems.hex_e3.hex_0c.Thm_OracleDistill_lemma_30
-- name    : OracleDistill.lemma_30
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:30.293064+00:00
-- url     : https://prove2.me/theorems/e30c96a9-d479-557f-8a69-fa985701c497
-- title:
--   Lemma 30 — bounds on the tail and signal vectors of the Construction 3 linear system
-- statement:
--   (Bounds on the source vector; arXiv:2609.31596v1, Lemma 30, p. 74). Every tail sum with `1 ≤ k ≤ n` satisfies `|e_k| ≤ √2 · 2^{−nI(β)/2}` (E21), so the tail vector satisfies `‖e⃗‖₂ ≤ 2√(αn) 2^{−nI(β)/2}` (E22), and, if `α < 1/4` and `η ≤ 1/2`, the signal vector satisfies `‖s⃗‖₂ ≤ 2η · 2^{nH(2α)/2}` (E23). (`r = ⌊αn⌋`, `α > 0`, `β ∈ (0, 1/2)`, `n ≥ 1`, `η ≥ 0`.)
--
--   Differences from the source:
--   - encoding: tail and signal vectors of (E19) → tailSum, tailVec, signalVec for every n ≥ 1, α > 0, β ∈ (0,1/2), η ≥ 0; reason: same statement
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 30, p. 74

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 30** (Bounds on the source vector; arXiv:2609.31596v1, Lemma 30, p. 74). Every tail sum
with `1 ≤ k ≤ n` satisfies `|e_k| ≤ √2 · 2^{−nI(β)/2}` (E21), so the tail vector satisfies
`‖e⃗‖₂ ≤ 2√(αn) 2^{−nI(β)/2}` (E22), and, if `α < 1/4` and `η ≤ 1/2`, the signal vector satisfies
`‖s⃗‖₂ ≤ 2η · 2^{nH(2α)/2}` (E23). (`r = ⌊αn⌋`, `α > 0`, `β ∈ (0, 1/2)`, `n ≥ 1`, `η ≥ 0`.) -/
theorem lemma_30 (n : ℕ) (hn : 1 ≤ n) (α β : ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      |tailSum n β k| ≤ Real.sqrt 2 * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β / 2))) ∧
    vnormR (tailVec n (Nat.floor (α * n)) β) ≤
      2 * Real.sqrt (α * n) * (2 : ℝ) ^ (-((n : ℝ) * Ibeta β / 2)) ∧
    (∀ η : ℝ, α < 1 / 4 → 0 ≤ η → η ≤ 1 / 2 →
      vnormR (signalVec n (Nat.floor (α * n)) β η) ≤
        2 * η * (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α) / 2)) := by sorry

end OracleDistill
