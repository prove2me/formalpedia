-- Prove2me | Theorems.hex_f2.hex_28.Thm_PriceCapacities_UpperBound_AssumingTerminalEmbedding_theorem_9_1
-- name    : PriceCapacities.UpperBound.AssumingTerminalEmbedding.theorem_9_1
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:37:39.99172+00:00
-- url     : https://prove2.me/theorems/f22875be-36e6-4972-a8ea-ada82d200a82
-- title:
--   Theorem 9.1 — Dimension-independent Euclidean power costs assuming terminal embeddings
-- statement:
--   Assume the Euclidean terminal embedding theorem. Fix an integer $z\ge2$. For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in Euclidean space of arbitrary dimension admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O_z\!\left(k\varepsilon^{-z}\min\{k,\varepsilon^{-2}\}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   M. Prabhu, C. Schwiegelshohn, S. Shyam, The Price of Capacities for Clustering Coresets, Theorem 9.1. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Unconditional.lean#L52

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound.AssumingTerminalEmbedding

theorem theorem_9_1 (hTE : TerminalEmbeddingLemma) (z : ℕ) (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * ε⁻¹ ^ z * min (k : ℝ) (ε⁻¹ ^ 2)) * plog (k / ε) ^ C := by sorry

end PriceCapacities.UpperBound.AssumingTerminalEmbedding
