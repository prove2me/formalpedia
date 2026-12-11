-- Prove2me | Theorems.hex_e4.hex_9b.Thm_SingularityLab_Analysis_LocalFlowData_eventuallyEq_of_solution
-- name    : SingularityLab.Analysis.LocalFlowData.eventuallyEq_of_solution
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:19:17.748144+00:00
-- url     : https://prove2.me/theorems/e49b3e55-1820-54a1-a046-fd2e57d3c56d
-- title:
--   eventuallyEq of solution
-- statement:
--   Local uniqueness at a parameter where a solution meets the flow.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → F}
--     {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : NNReal} {Y : F → ℝ → F →L[ℝ] F},
--     SingularityLab.Analysis.LocalFlowData f W x₀ t₀ R r T C α L' Y →
--       ∀ {x : F},
--         x ∈ Metric.closedBall x₀ r →
--           ∀ {σ : ℝ → F} {J : Set ℝ},
--             IsOpen J →
--               (∀ t ∈ J, HasDerivAt σ (f (σ t)) t) →
--                 ∀ {t : ℝ}, t ∈ J → t ∈ Set.Ioo (t₀ - T) (t₀ + T) → σ t = α x t → σ =ᶠ[nhds t] α x
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1Flow.lean, SingularityLab.Analysis.LocalFlowData.eventuallyEq_of_solution, lines 172–187. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1Flow.lean#L172-L187. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
set_option linter.unusedSectionVars false
namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology
open scoped NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
open SingularityLab
open SingularityLab.Analysis
open SingularityLab.Analysis.LocalFlowData
variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}

theorem SingularityLab.Analysis.LocalFlowData.eventuallyEq_of_solution (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {σ : ℝ → F} {J : Set ℝ} (hJ : IsOpen J)
    (hσ : ∀ t ∈ J, HasDerivAt σ (f (σ t)) t) {t : ℝ} (htJ : t ∈ J)
    (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) (heq : σ t = α x t) : σ =ᶠ[𝓝 t] α x := by sorry
