-- Prove2me | Theorems.hex_ec.hex_ee.Thm_PriceCapacities_UpperBound_theorem_9_1
-- name    : PriceCapacities.UpperBound.theorem_9_1
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:03:44.467798+00:00
-- url     : https://prove2.me/theorems/ecee0a62-5b74-5450-8324-0bc36af5009e
-- title:
--   Theorem 9.1 — Dimension-independent Euclidean power costs assuming Dudley and terminal embeddings
-- statement:
--   Assume Dudley's inequality and the Euclidean terminal embedding theorem. Fix an integer $z\ge2$. For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in Euclidean space of arbitrary dimension admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O_z\!\left(k\varepsilon^{-z}\min\{k,\varepsilon^{-2}\}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Theorem 9.1 (repository formulation). https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/8b06a8828641f2f764dd8476ae5be2dea3b0a3be/CapacitatedCoresetsUpperBounds/Section9.lean#L880

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound

theorem theorem_9_1 (hTE : TerminalEmbeddingLemma) (hDudley : DudleyInequality) (z : ℕ)
    (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * ε⁻¹ ^ z * min (k : ℝ) (ε⁻¹ ^ 2)) * plog (k / ε) ^ C := by sorry

end PriceCapacities.UpperBound
