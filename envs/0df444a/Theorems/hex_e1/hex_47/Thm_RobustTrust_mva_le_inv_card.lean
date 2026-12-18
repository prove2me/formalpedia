-- Prove2me | Theorems.hex_e1.hex_47.Thm_RobustTrust_mva_le_inv_card
-- name    : RobustTrust.mva_le_inv_card
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:16:30.207354+00:00
-- url     : https://prove2.me/theorems/e147e65c-9957-55f8-846d-86ac42e677d7
-- title:
--   Linearly independent finite support: $\mathrm{MVA}(\tau)\le 1/R(\tau)$
-- statement:
--   Let $\mu_0$ be a full-support prior on the finite state space $\Omega$, and let $\tau$ be a Bayes-plausible distribution of posteriors with barycenter $\mu_0$ whose support $M$ is finite. Suppose the rank equals the number of support points,
--   $$R(\tau)=|M|,$$
--   that is, the possible posteriors are linearly independent. Then
--   $$\mathrm{MVA}(\tau)\le\frac1{R(\tau)}.$$
--
--   Together with the general lower bound $\mathrm{MVA}(\tau)\ge 1/R(\tau)$, this gives clause (4) of Theorem 3: $\mathrm{MVA}(\tau)=1/R(\tau)$ when the posteriors are linearly independent.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Theorem 3 (4), p. 23 (PDF 24); Lemma 6 part 2, p. 55 (PDF 56)

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem mva_le_inv_card {Ω : Type} [Fintype Ω] (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (hfin : (adviserSupport τ).Finite)
    (hR : adviceRank τ = (adviserSupport τ).ncard) :
    mva τ μ₀ ≤ 1 / (adviceRank τ : ℝ) := by sorry

end RobustTrust
