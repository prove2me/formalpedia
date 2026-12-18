-- Prove2me | Theorems.hex_e1.hex_a2.Thm_OracleDistill_lemma_23
-- name    : OracleDistill.lemma_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:10.404429+00:00
-- url     : https://prove2.me/theorems/e1a2a47a-58a8-590a-a1e0-f7412ccff6d1
-- title:
--   Lemma 23 — E(p) continuous strictly decreasing; unique crossing p* and its characterization
-- statement:
--   (Monotonicity of the minimum in `p`; arXiv:2609.31596v1, Lemma 23, p. 62). Let `0 < λ₁ < λ₂ ≤ 1` and `E(p) = min_{λ∈[λ₁,λ₂]} (D(λ‖p) − H̄(λ))` (C63). (i) On `0 < p ≤ min{λ₂, 1/2}`, `E` is continuous and strictly decreasing, and `E(p) → ∞` as `p → 0+`. (ii) Let `c ≥ 0` and `t > 0`. If `λ₂ ≤ 1/2`, or if `λ₂ = 1`, `λ₁ ≤ 1/2` and `t > c − 1`, then there is a unique `p* ∈ (0, min{λ₂, 1/2})` with `min{c + E(p*), D(λ₂‖p*)} = t`. (iii) For this `p*`, `p ∈ (0, min{λ₂, 1/2}]` satisfies `min{c + E(p), D(λ₂‖p)} > t` iff `p < p*`.
--
--   Differences from the source:
--   - encoding: E(p) and its limit ∞ → EReal-valued E; continuity and limit in the EReal topology; reason: values are finite on the range; same statement
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 23, p. 62

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 23** (Monotonicity of the minimum in `p`; arXiv:2609.31596v1, Lemma 23, p. 62). Let
`0 < λ₁ < λ₂ ≤ 1` and `E(p) = min_{λ∈[λ₁,λ₂]} (D(λ‖p) − H̄(λ))` (C63).
(i) On `0 < p ≤ min{λ₂, 1/2}`, `E` is continuous and strictly decreasing, and `E(p) → ∞` as `p → 0+`.
(ii) Let `c ≥ 0` and `t > 0`. If `λ₂ ≤ 1/2`, or if `λ₂ = 1`, `λ₁ ≤ 1/2` and `t > c − 1`, then there
is a unique `p* ∈ (0, min{λ₂, 1/2})` with `min{c + E(p*), D(λ₂‖p*)} = t`.
(iii) For this `p*`, `p ∈ (0, min{λ₂, 1/2}]` satisfies `min{c + E(p), D(λ₂‖p)} > t` iff `p < p*`. -/
theorem lemma_23 (l₁ l₂ : ℝ) (h0 : 0 < l₁) (h12 : l₁ < l₂) (h1 : l₂ ≤ 1) :
    let E : ℝ → EReal := fun p => ⨅ l ∈ Set.Icc l₁ l₂, (klB l p - ((Hbar l : ℝ) : EReal))
    (ContinuousOn E (Set.Ioc 0 (min l₂ (1 / 2))) ∧ StrictAntiOn E (Set.Ioc 0 (min l₂ (1 / 2))) ∧
      Tendsto E (𝓝[>] 0) (𝓝 ⊤)) ∧
    (∀ c t : ℝ, 0 ≤ c → 0 < t → (l₂ ≤ 1 / 2 ∨ (l₂ = 1 ∧ l₁ ≤ 1 / 2 ∧ c - 1 < t)) →
      ∃! ps : ℝ, ps ∈ Set.Ioo 0 (min l₂ (1 / 2)) ∧ min ((c : EReal) + E ps) (klB l₂ ps) = t) ∧
    (∀ c t : ℝ, 0 ≤ c → 0 < t → (l₂ ≤ 1 / 2 ∨ (l₂ = 1 ∧ l₁ ≤ 1 / 2 ∧ c - 1 < t)) →
      ∀ ps ∈ Set.Ioo 0 (min l₂ (1 / 2)), min ((c : EReal) + E ps) (klB l₂ ps) = t →
        ∀ p ∈ Set.Ioc 0 (min l₂ (1 / 2)),
          ((t : EReal) < min ((c : EReal) + E p) (klB l₂ p) ↔ p < ps)) := by sorry

end OracleDistill
