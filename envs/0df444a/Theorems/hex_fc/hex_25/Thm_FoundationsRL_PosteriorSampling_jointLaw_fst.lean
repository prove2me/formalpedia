-- Prove2me | Theorems.hex_fc.hex_25.Thm_FoundationsRL_PosteriorSampling_jointLaw_fst
-- name    : FoundationsRL.PosteriorSampling.jointLaw_fst
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:32.91003+00:00
-- url     : https://prove2.me/theorems/fc258958-3f76-45ee-8693-f7f08885d353
-- title:
--   The model marginal of the joint law is the prior
-- statement:
--   Under the joint law $\mathbb P$ of $(M^\star,H^n)$ obtained by drawing $M^\star\sim\mu$ and running the policy for $n$ rounds, the marginal law of $M^\star$ is the prior:
--
--   $$\mathbb P(M^\star\in\cdot)=\mu.$$
--
--   Running the algorithm does not change the law of the model; this is used to transfer integrability of mean rewards from $\mu$ to the joint law.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_d4.hex_66.Def_FoundationsRL_PosteriorSampling_jointLaw

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem jointLaw_fst {A : ℕ} (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (π : BanditPolicy A) (n : ℕ) :
    (jointLaw μ π n).map Prod.fst = μ := by sorry

end FoundationsRL.PosteriorSampling
