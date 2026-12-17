-- Prove2me | Theorems.hex_e5.hex_de.Thm_MmsApsXos_theorem_E_2
-- name    : MmsApsXos.theorem_E_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:01.055503+00:00
-- url     : https://prove2.me/theorems/e5deb418-9634-5d75-bd90-8df023f348bb
-- title:
--   Sufficient condition (7) for γ_n^{n0}(β,ε) ≥ ρ, α ≤ 3/11 (corrected: ρ ≤ β)
-- statement:
--   Let $\varepsilon>0$, $0<\alpha\le3/11$, $\alpha+\varepsilon\le\rho<1$, $\beta\ge\alpha+\varepsilon$ with $\rho\le\beta$, and integers $1\le d\le n$, $n_0$. If
--   $$\frac{2(\beta-\rho+(\alpha+\varepsilon)\ln(\rho/\beta))}{1-\alpha}\ge\frac{n_0}n+\frac{d(1-\rho/\beta)}n+\frac{2(1-\rho/\beta)}{(\rho/\beta)(\rho d/\beta+1)}+\frac{2(\beta-\varepsilon-\alpha)}{d(1-\alpha)},$$
--   then the process of Definition E.1 satisfies $\gamma^{n_0}_n(\beta,\varepsilon)\ge\rho$.
--
--   Differences from the source:
--   - correction: α + ε ≤ ρ < 1 and β ≥ α + ε (ρ may exceed β) → additionally ρ ≤ β; reason: false as printed: α = 1/4, ε = 0.01, β = 0.3, ρ = 0.4, n = 100, n0 = d = 1 satisfy (7) but γ^1 = β < ρ; the proof (Lemma E.1, sums from ⌈ρd/β⌉ to d − 1) presupposes ρ ≤ β; excluded: ρ > β, where the conclusion fails already at n0 = 1
--   - reading: α unrestricted in the statement → 0 < α ≤ 3/11; reason: Definition E.1 (α ≤ 3/11) and α an approximation ratio
--   - encoding: integer d ≤ n → 1 ≤ d ≤ n; reason: (7) divides by d
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem E.2, p. 66

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes

namespace MmsApsXos

/-- **Theorem E.2** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem E.2,
p. 66), corrected. For `ε > 0` let `α + ε ≤ ρ < 1`, consider `γ^k_n = γ^k_n(β, ε)`
(Definition E.1) with `β ≥ α + ε` and **`ρ ≤ β`**, and an integer `1 ≤ d ≤ n`. If
`2(β − ρ + (α+ε) ln(ρ/β))/(1−α) ≥ n0/n + d(1 − ρ/β)/n + 2(1 − ρ/β)/((ρ/β)(ρd/β + 1))
 + 2(β − ε − α)/(d(1−α))` (7), then `γ^{n0}_n ≥ ρ`.

**Formalization Note.** Section E treats `α ≤ 3/11`; `α > 0` is an approximation ratio; `d ≥ 1`
because (7) divides by `d`. Correction: as printed (no `ρ ≤ β`) the claim is false — `α = 1/4`,
`ε = 0.01`, `β = 0.3`, `ρ = 0.4`, `n = 100`, `n0 = d = 1` satisfy (7) while `γ^1_n = β < ρ`. The
proof (Lemma E.1, sums from `⌈ρd/β⌉` to `d − 1`) presupposes `ρ ≤ β`. `γ^{n0}_n` is
`gammaE α n β ε n0`. -/
theorem theorem_E_2 (α ε ρ β : ℝ) (hα0 : 0 < α) (hα : α ≤ 3 / 11) (hε : 0 < ε)
    (hρ1 : α + ε ≤ ρ) (hρ2 : ρ < 1) (hβ : α + ε ≤ β) (hρβ : ρ ≤ β) (n n0 d : ℕ)
    (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (h7 : (n0 : ℝ) / n + d * (1 - ρ / β) / n + 2 * (1 - ρ / β) / ((ρ / β) * (ρ * d / β + 1)) +
        2 * (β - ε - α) / (d * (1 - α)) ≤
      2 * (β - ρ + (α + ε) * Real.log (ρ / β)) / (1 - α)) :
    ρ ≤ gammaE α n β ε n0 := by sorry

end MmsApsXos
