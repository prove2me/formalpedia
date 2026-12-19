-- Prove2me | Theorems.hex_ef.hex_e4.Thm_Gaps246_smooth_of_explicit50
-- name    : Gaps246.smooth_of_explicit50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:35:18.101515+00:00
-- url     : https://prove2.me/theorems/efe4155d-8e79-5f23-8b2b-343631c556fd
-- title:
--   A smooth sieve weight from a rational dimension 50 certificate
-- statement:
--   Suppose a rational enlarged-simplex certificate exists in dimension $50$. Then for some $0\leq\varepsilon\leq 1$, $0<\theta<1/2$ with $(1+\varepsilon)\theta<1$, and $0<\delta<\theta/2$, there is a smooth function $F$ supported in the enlarged simplex satisfying $\int F^2 < (\theta/2-\delta)\sum_i J_\varepsilon^{(i)}(F)$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Gap246/Endgame/{Mollify,Main,ThetaBV}.lean and prerequisites. Adapted to isolate the smooth witness from the level of distribution.

import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
import Definitions.hex_55.hex_64.Def_PG246_RationalCertificate
open MeasureTheory Gaps246

theorem Gaps246.smooth_of_explicit50 (hCert : PrimeGaps.ExistsEpsCert 50) :
    ∃ ε θ : ℝ, 0 ≤ ε ∧ ε ≤ 1 ∧ 0 < θ ∧ θ < 1 / 2 ∧ 1 + ε < 1 / θ ∧
    ∃ F : EuclideanSpace ℝ (Fin 50) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      Function.support F ⊆ enlargedSimplex 50 ε ∧
      ∃ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) (θ / 2) ∧ (1 + ε) * θ < 1 ∧
        (∫ x in enlargedSimplex 50 ε, (F x) ^ 2) <
          (θ / 2 - δ) * (∑ m, jEps 50 ε m F) := by sorry
