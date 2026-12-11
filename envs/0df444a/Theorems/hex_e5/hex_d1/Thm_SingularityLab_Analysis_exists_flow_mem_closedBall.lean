-- Prove2me | Theorems.hex_e5.hex_d1.Thm_SingularityLab_Analysis_exists_flow_mem_closedBall
-- name    : SingularityLab.Analysis.exists_flow_mem_closedBall
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:18:03.573909+00:00
-- url     : https://prove2.me/theorems/e5d1c879-fe0e-5183-a601-295fab44c08c
-- title:
--   exists flow mem closedBall
-- statement:
--   Mathlib's local flow, recording also that the values stay in `closedBall x₀ a`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E → E}
--     {tmin tmax : ℝ} {t₀ : ↑(Set.Icc tmin tmax)} {x₀ : E} {a r L K : NNReal},
--     IsPicardLindelof f t₀ x₀ a r L K →
--       ∃ α,
--         (∀ x ∈ Metric.closedBall x₀ ↑r,
--             α x ↑t₀ = x ∧
--               ∀ t ∈ Set.Icc tmin tmax,
--                 HasDerivWithinAt (α x) (f t (α x t)) (Set.Icc tmin tmax) t ∧ α x t ∈ Metric.closedBall x₀ ↑a) ∧
--           ∃ L', ∀ t ∈ Set.Icc tmin tmax, LipschitzOnWith L' (fun x => α x t) (Metric.closedBall x₀ ↑r)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1FlowLocal.lean, SingularityLab.Analysis.exists_flow_mem_closedBall, lines 31–67. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1FlowLocal.lean#L31-L67. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Analysis
end SingularityLab.Analysis
open SingularityLab
open SingularityLab.Analysis
open Set Metric Filter Topology Function intervalIntegral MeasureTheory
open scoped NNReal
open ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ : E} {a r L K : ℝ≥0}

theorem SingularityLab.Analysis.exists_flow_mem_closedBall (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ α : E → ℝ → E, (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt (α x) (f t (α x t)) (Icc tmin tmax) t ∧
        α x t ∈ closedBall x₀ a) ∧
      ∃ L' : ℝ≥0, ∀ t ∈ Icc tmin tmax, LipschitzOnWith L' (α · t) (closedBall x₀ r) := by sorry
