-- Prove2me | Theorems.hex_ff.hex_b8.Thm_PersuasionStopping_theorem_3
-- name    : PersuasionStopping.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:30.213987+00:00
-- url     : https://prove2.me/theorems/ffb89bf7-70b9-577f-96ab-e52039a3ed08
-- title:
--   Theorem 3 — time-risk loving: (OC-C) binds on [0, t̄] when t̄ < T̄
-- statement:
--   Let $T=[0,\bar T]$ and $U,V$ be twice differentiable in $t$. Suppose ($V''_t>0$ and $U''_t\ge0$) or ($V'_t>0$, $V''_t\ge0$ and $U''_t>0$) at every $(\mu,t)$. If $f,\Lambda$ solve (D) and $\bar t=\sup\operatorname{supp}(f)<\bar T$, then (OC-C) binds at every $t\in[0,\bar t]$: $\int_{y>t}U(\mu,y)\,f(d\mu,dy)=U(\int_{y>t}\mu\,f(d\mu,dy),t)$.
--
--   Differences from the source:
--   - reading: V″_t, U″_t, V′_t sign conditions → at every (μ,t) ∈ Δ(Θ) × T, with U1, U2, V1, V2 the first and second derivatives of U(μ,·), V(μ,·) within T (one-sided at the ends); reason: §4: "U, V are twice differentiable in t" (p. 14)
--   - reading: "f, Λ solve (D)" → SolvesD f Λ: f attains sup_f inf_Λ L and Λ attains inf_Λ sup_f L; reason: the meaning in Lemma 1 (p. 7)
--   - reading: the theorem does not repeat Assumptions 1 and 2 → Assumptions 1 and 2 are hypotheses; reason: maintained "for the remainder of the paper" (p. 7); they make (D) solvable
--   - encoding: (OC-C) binding for all t ≤ t̄ → G(f)(t) = 0 for every t ∈ [0, t̄]; reason: t ≥ 0 in the time space; t̄ < Tbar puts these t in T°
--   - reading: compact time space T, "a continuous interval throughout the body" → T = [0, Tbar] with Tbar > 0; reason: the body's convention (Section 4 writes T = [0, T̄]); the continuum is kept, finite T is not used
--   - encoding: U and V indirect utilities (no measurability stated) → U and V Borel measurable (Model.Standing); reason: makes ∫ V df and ∫ U df Lebesgue integrals; excludes no case in which the paper's integrals are defined
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Theorem 3, p. 15

import Mathlib
import Definitions.hex_ab.hex_db.Def_PersuasionStopping_TimeRisk

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Theorem 3** (Time-risk loving; arXiv:2406.12278v4, Theorem 3, p. 15). Let `T = [0, Tbar]` and
`U, V` be twice differentiable in `t` (§4, p. 14), with first and second time derivatives
`U1, U2, V1, V2`. Suppose `(V''_t > 0, U''_t ≥ 0)` or `(V'_t > 0, V''_t ≥ 0, U''_t > 0)`. If `f`, `Λ`
solve (D) and `t̄ = sup supp(f) < Tbar`, then (OC-C) must be binding for all `t ≤ t̄`. -/
theorem theorem_3 {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h1 : M.Assumption1) (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V2 μ t ∧ 0 ≤ U2 μ t) ∨
      (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V1 μ t ∧ 0 ≤ V2 μ t ∧ 0 < U2 μ t))
    (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (hD : M.SolvesD f Λ)
    (htbar : Model.supTime f < M.Tbar) :
    ∀ t, 0 ≤ t → t ≤ Model.supTime f → M.slack f t = 0 := by sorry

end PersuasionStopping
