-- Prove2me | Theorems.hex_f1.hex_04.Thm_WSSRobust_proposition_49
-- name    : WSSRobust.proposition_49
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:13.463303+00:00
-- url     : https://prove2.me/theorems/f10452c3-7385-5be8-b6cb-b7e3fb2eb751
-- title:
--   Proposition 49 (unbiased noise: exact tail identity): $\mathbb E_{\rm noise}\Pr^{\otimes\rho_i}[L>\delta]=\Pr^{\rho^{\otimes n}}[L>\delta]\le a(n,d)e^{-2n\delta^2}$
-- statement:
--   There is an absolute constant $c>0$ such that the following holds for all $n\ge1$, $d$, states $\rho$ ($L=\tfrac12\|\lambda/n-\operatorname{spec}\rho\|_1$), all unbiased random product inputs $\rho_1,\dots,\rho_n$ and all $\delta>0$.
--
--   - $\mathbb E_{\rm noise}[\Pr^{\rho_1\otimes\cdots\otimes\rho_n}_{\rm meas}[L>\delta]]=\Pr^{\rho^{\otimes n}}_{\rm meas}[L>\delta]\le(n+1)^{c\,d^2}e^{-2n\delta^2}$.
--   - For every $s>0$, the noise-probability that $\Pr^{\rho_1\otimes\cdots\otimes\rho_n}_{\rm meas}[L>\delta]>s$ is at most $(n+1)^{c\,d^2}e^{-2n\delta^2}/s$.
--
--   Differences from the source:
--   - reading: a(n,d) = (n+1)^{O(d²)} → one existential absolute constant, quantified before n, d and every other variable; reason: the paper's O(·) is uniform in n and d; an absolute constant is its strongest reading
--   - encoding: mutually independent random channels E_i, admissible almost surely → mutually independent random states ρ_i = E_i(ρ) (measurable, and states almost surely); reason: the statements depend on the channels only through ρ_i, and every family of random states is realised by replacement channels
--   - encoding: random product error channel (admissible a.s. for the budget ε of §4.7) → no budget assumed; reason: ε plays no role in the statement and every state satisfies T(ρ_i, ρ) ≤ 1, so the union over ε of the source's classes is the Lean class
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Proposition 49, p. 26

import Mathlib
import Definitions.hex_b7.hex_82.Def_WSSRobust_RandomNoise
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Proposition 49 (Unbiased noise: exact tail identity), arXiv:2610.03582v3, p. 26. There is an
absolute constant `c > 0` (the exponent of `a(n, d) = (n + 1)^{O(d²)}`, Theorem 3) such that for
all `n ≥ 1`, `d`, states `ρ` (`L = ½‖λ/n − spec ρ‖₁`) and every unbiased random product input
`ρ_1, …, ρ_n`, for every `δ > 0`:
`E_noise[Pr^{ρ_1 ⊗ ⋯ ⊗ ρ_n}_meas[L > δ]] = Pr^{ρ^{⊗n}}_meas[L > δ] ≤ (n + 1)^{c d²} e^{−2nδ²}`,
and for every `s > 0` the noise-probability that `Pr^{ρ_1 ⊗ ⋯ ⊗ ρ_n}_meas[L > δ] > s` is at most
`(n + 1)^{c d²} e^{−2nδ²}/s`. -/
theorem proposition_49 :
    ∃ c : ℝ, 0 < c ∧ ∀ (d n : ℕ), 1 ≤ n → ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ρs : Fin n → Ω → Fin d → Fin d → ℂ), IsRandomProductInput P ρs → IsUnbiased P ρs ρ →
      ∀ δ : ℝ, 0 < δ →
        ∫ ω, probMeas (realizedInput ρs ω) (fun lam => δ < loss (spec ρ) lam) ∂P =
            probMeas (piKron n ρ) (fun lam => δ < loss (spec ρ) lam) ∧
        probMeas (piKron n ρ) (fun lam => δ < loss (spec ρ) lam) ≤
            ((n : ℝ) + 1) ^ (c * (d : ℝ) ^ 2) * Real.exp (-2 * n * δ ^ 2) ∧
        ∀ s : ℝ, 0 < s →
          P {ω | s < probMeas (realizedInput ρs ω) (fun lam => δ < loss (spec ρ) lam)} ≤
            ENNReal.ofReal (((n : ℝ) + 1) ^ (c * (d : ℝ) ^ 2) * Real.exp (-2 * n * δ ^ 2) / s) := by sorry

end WSSRobust
