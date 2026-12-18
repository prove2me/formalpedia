-- Prove2me | Theorems.hex_e2.hex_6b.Thm_KidneyCore_theorem_7
-- name    : KidneyCore.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:40.781058+00:00
-- url     : https://prove2.me/theorems/e26b36d0-cb33-591f-89de-7c1f6f797cf7
-- title:
--   Theorem 7 — logarithmic supplementation for every fixed cycle bound
-- statement:
--   For every fixed $g,p,\Delta$ with $\Delta\ge2$, one constant $C(g,p,\Delta)>0$, chosen before the market, group assignment, and graph realization, gives both $\mathbb E[d(G)]\le C\log(|V|+2)$ and $\Pr(d(G)\le C\log(|V|+2))\ge1-(|V|+2)^{-4}$. For every realization, the minimum donor budget also admits a Pareto-optimal supplemented-core exchange in that same augmentation.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Theorem 7

import Definitions.hex_dc.hex_04.Def_KidneyCore_ParetoOptimal
import Definitions.hex_8f.hex_40.Def_KidneyCore_RandomCompatibilityModel

namespace KidneyCore

open MeasureTheory

/-- Theorem 7, arXiv:2602.10725v2, p. 46: one constant depending only on `(g,p,Δ)` controls the
expectation and fourth-power tail, and the same donor budget admits a Pareto-optimal core exchange. -/
theorem theorem_7 :
    ∀ (g : ℕ) (p : ℝ) (Δ : ℕ), 0 < g → 0 < p → p ≤ 1 → 2 ≤ Δ →
      ∃ C : ℝ, 0 < C ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω) (d : Ω → ℕ),
          M.HasParameters g p Δ →
          (∀ ω, IsDonorRequirement (M.economyAt ω) (d ω)) →
          Integrable (fun ω => (d ω : ℝ)) M.μ →
          (∫ ω, (d ω : ℝ) ∂M.μ) ≤ logarithmicBound C (Nat.card V) ∧
          M.μ {ω | (d ω : ℝ) ≤ logarithmicBound C (Nat.card V)} ≥
            1 - fourthPowerTail (Nat.card V) ∧
          (∀ ω, HasParetoSupplementedCoreAtMost (M.economyAt ω) (d ω)) := by sorry

end KidneyCore
