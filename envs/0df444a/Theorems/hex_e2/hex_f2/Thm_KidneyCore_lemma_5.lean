-- Prove2me | Theorems.hex_e2.hex_f2.Thm_KidneyCore_lemma_5
-- name    : KidneyCore.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:09.444524+00:00
-- url     : https://prove2.me/theorems/e2f2c41a-230f-5551-9659-62ff49b55fb0
-- title:
--   Lemma 5 — simultaneous logarithmic aggregate-pattern rounding
-- statement:
--   There is one $C_0(g,p)>0$ such that, with probability at least $1-(|V|+2)^{-4}$, every feasible fractional exchange in the realized three-cycle graph simultaneously has an original-pool integral rounding with aggregate positive deficit at most $C_0\log(|V|+2)$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Lemma 5

import Definitions.hex_e6.hex_a0.Def_KidneyCore_FractionalExchange
import Definitions.hex_8f.hex_40.Def_KidneyCore_RandomCompatibilityModel

namespace KidneyCore

/-- Lemma 5, arXiv:2602.10725v2, p. 15: with explicit high probability the rounding conclusion
holds simultaneously for every graph-dependent fractional exchange. -/
theorem lemma_5 :
    ∀ (g : ℕ) (p : ℝ), 0 < g → 0 < p → p ≤ 1 →
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω),
          M.HasParameters g p 3 →
          M.μ {ω | ∀ y : FractionalExchange (M.economyAt ω).graph, y.IsFeasible →
            ∃ X : Exchange (M.economyAt ω).graph,
              (aggregateDeficit (M.economyAt ω)
                (y.utilityFloor (M.economyAt ω)) X : ℝ) ≤
                  logarithmicBound C₀ (Nat.card V)} ≥
            1 - fourthPowerTail (Nat.card V) := by sorry

end KidneyCore
