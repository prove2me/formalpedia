-- Prove2me | Theorems.hex_eb.hex_2e.Thm_NatInvMeasMWU_corollary_5_3
-- name    : NatInvMeasMWU.corollary_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:32.917523+00:00
-- url     : https://prove2.me/theorems/eb2e9bee-a787-5a76-8df2-3a3959a838b7
-- title:
--   Corollary 5.3 — the space-average strategy cost equals the cost at the Nash equilibrium
-- statement:
--   Let $N>0$, $a>0$, $b\in(0,1)$ and $x\in(0,1)$. There is a probability measure $\mu$ on $[0,1]$ with $\mu(\omega(x,f_{MW}))=1$, $f_{MW}$-invariant, such that the space-average cost of each strategy equals its cost at the Nash equilibrium $b$: $\int c(1)\,d\mu=c(1)(b)$ and $\int c(2)\,d\mu=c(2)(b)$, where $c(1)(t)=(1-b)Nt$ and $c(2)(t)=bN(1-t)$.
--
--   Differences from the source:
--   - generalization: there exists a probability measure μ on the ω-limit set → such a measure that is moreover f_MW-invariant; reason: Theorem 4.1 yields an invariant measure; dropping the clause gives the source
--   - reading: "the space-average cost … is equal to the cost at the Nash equilibrium" for "the cost function" → one measure μ for which both strategy costs c(1), c(2) of (10) (α = 1 − b, β = b) satisfy ∫ c(j) dμ = c(j)(b); reason: the paragraph before the corollary says the cost observable is linear, which identifies the strategy costs of (10), not the quadratic social cost
--   - reading: population size N > 0 and Section 5 parameters → explicit binders 0 < N, 0 < a, 0 < b < 1; reason: standing assumptions of Section 5.1 (p. 8)
--   - encoding: invariance μ(f⁻¹A) = μ(A) for every Borel A → Mathlib MeasurePreserving f μ μ (f measurable and map f μ = μ); reason: f is continuous, hence Borel measurable, so the measurability clause excludes nothing
--   - encoding: Borel measures on [0,1] and Lebesgue measure on [0,1] → measures on the subtype unitInterval = Icc 0 1, with volume the restricted Lebesgue measure; reason: same σ-algebra and same measures; f_MW is the restriction fMWI of the real formula, which maps [0,1] into itself
-- source:
--   arXiv:2607.21805v1, Corollary 5.3, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory

namespace NatInvMeasMWU

/-- **Corollary 5.3** (arXiv:2607.21805v1, p. 9 (PDF 10)). In the two-strategy congestion game
with population size `N > 0` and MWU parameters `a > 0`, `b ∈ (0,1)`, for every `x ∈ (0,1)` there
is a probability measure `μ` on the ω-limit set `ω(x, f_MW)`, which is moreover `f_MW`-invariant,
such that the space-average cost of each strategy equals its cost at the Nash equilibrium `b`:
`∫ c(1) dμ = c(1)(b)` and `∫ c(2) dμ = c(2)(b)`, where `c(1)(t) = (1−b)Nt`, `c(2)(t) = bN(1−t)`. -/
theorem corollary_5_3 (N a b : ℝ) (hN : 0 < N) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (x : unitInterval) (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧ μ (omegaLim (fMWI a b) x) = 1 ∧
      MeasurePreserving (fMWI a b) μ μ ∧
      ∫ t, cost1 N b t ∂μ = cost1 N b b ∧ ∫ t, cost2 N b t ∂μ = cost2 N b b := by sorry

end NatInvMeasMWU
