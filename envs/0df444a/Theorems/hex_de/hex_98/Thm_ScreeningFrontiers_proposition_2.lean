-- Prove2me | Theorems.hex_de.hex_98.Thm_ScreeningFrontiers_proposition_2
-- name    : ScreeningFrontiers.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:02.047479+00:00
-- url     : https://prove2.me/theorems/de98504b-c31a-5799-ab14-8866094437dd
-- title:
--   Proposition 2 — log-modular marginal values make a deterministic mechanism optimal
-- statement:
--   Let $X=[0,1]$, $v(0,t)=0$, $v$ satisfy the main model's standing assumptions, be strictly increasing in $x$ with partial derivative $v_x$ continuous on $[0,1]\times T$. If $v_x$ is strictly log-supermodular or weakly log-submodular, then for every admissible type distribution and redistributive welfare weight some deterministic mechanism into $[0,1]$ is optimal among all stochastic mechanisms $T\to\Delta([0,1])\times\mathbb R$.
--
--   Differences from the source:
--   - reading: "optimal menu" (robust optimality, p. 13) → the conclusion for every admissible type distribution and every redistributive welfare weight; reason: the paper's results are stated for all F and λ (p. 13)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - encoding: X = [0,1] augmented with ∅ → X = [0,1] with x = 0 as ∅; reason: v(0,t) = 0 makes x = 0 equivalent to ∅
--   - reading: v_x strictly log-supermodular / weakly log-submodular → multiplicative forms v_x(x,t)v_x(x',t') > (resp. ≤) v_x(x',t)v_x(x,t') for x < x', t < t'; reason: equivalent where v_x > 0; the multiplicative form gives the zero convention
--   - reading: v continuously differentiable in x → ∂ₓv exists on [0,1] (one-sided at the ends) and is continuous on [0,1] × [t̲,t̄]; reason: what the proof uses (p. 17)
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Proposition 2, p. 17

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_68.hex_87.Def_ScreeningFrontiers_Applications

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Proposition 2** (arXiv:2602.20087v2, Proposition 2, p. 17). Suppose `X = [0,1]` and `v(x,t)`
is continuously differentiable and strictly increasing in `x` with `v(0,t) = 0`. Then, if
`v_x(x,t)` is strictly log-supermodular or weakly log-submodular, a deterministic mechanism is
optimal.

The allocation `x = 0` (value `0`) is the outside option. The main model's standing assumptions
hold on `[0,1] × [t̲,t̄]` (continuity, `C¹` in `t`, strictly increasing in `t` for `x > 0`); `v_x` is
the partial derivative in `x`, continuous on `[0,1] × [t̲,t̄]`; log-modularity of `v_x` is stated
multiplicatively. "A deterministic mechanism is optimal" means: for every admissible type
distribution and redistributive welfare weight, some deterministic mechanism into `[0,1]` is
optimal among all stochastic mechanisms `T → ∆([0,1]) × ℝ`. -/
theorem proposition_2 (tl th : ℝ) (v : ℝ → ℝ → ℝ)
    (hreg : IsRegularValueOn (Icc (0 : ℝ) 1) tl th v)
    (hinc_t : ∀ x ∈ Ioc (0 : ℝ) 1, StrictMonoOn (v x) (Icc tl th))
    (h0 : ∀ t, v 0 t = 0)
    (vx : ℝ → ℝ → ℝ)
    (hvx : ∀ t ∈ Icc tl th, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => v y t) (vx x t) (Icc 0 1) x)
    (hvx_cont : ContinuousOn (fun z : ℝ × ℝ => vx z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ Icc tl th))
    (hinc_x : ∀ t ∈ Icc tl th, StrictMonoOn (fun x => v x t) (Icc 0 1))
    (hlog : (∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, x < x' →
        ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' → vx x t * vx x' t' > vx x' t * vx x t') ∨
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, x < x' →
        ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' → vx x t * vx x' t' ≤ vx x' t * vx x t'))
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) (densityMeasure tl th f) lam) :
    OptimalAmongStochastic v (Icc tl th) (Icc 0 1) (densityMeasure tl th f) lam (Icc 0 1) := by sorry

end ScreeningFrontiers
