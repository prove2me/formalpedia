-- Prove2me | Theorems.hex_fa.hex_b6.Thm_FoundationsRL_PosteriorSampling_roundJoint_fst
-- name    : FoundationsRL.PosteriorSampling.roundJoint_fst
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:37.039466+00:00
-- url     : https://prove2.me/theorems/fab6c609-75fe-4e3b-8375-d0a57f553237
-- title:
--   The history marginal of the round law is the history law
-- statement:
--   In the joint law of $(H^{t-1},(\pi^t,r^t,\pi^\star,f^\star))$, the marginal law of $H^{t-1}$ is the law of the history after $t-1$ rounds. Consequently the regular conditional distribution of the round given the history disintegrates this joint law against the history law.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem roundJoint_fst {A : ℕ} (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    (roundJoint μ sel π t).fst = histLaw μ π t := by sorry

end FoundationsRL.PosteriorSampling
