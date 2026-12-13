-- Prove2me | Theorems.hex_e7.hex_02.Thm_ElliottHalberstam_ehLevelTheta_of_ehLevel
-- name    : ElliottHalberstam.ehLevelTheta_of_ehLevel
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:52:11.464214+00:00
-- url     : https://prove2.me/theorems/e7029f06-18a2-5b6a-bdab-10175bc66e57
-- title:
--   From the π form to the ϑ form of EH, with a small loss in the level
-- statement:
--   Let $0 < \theta < \theta' \le 1$. If the level-$\theta'$ Elliott–Halberstam bound holds in the $\pi$ form, then the level-$\theta$ bound holds in the $\vartheta$ form: for every $A > 0$,
--   $$\sum_{1\le q\le x^\theta}\max_{(a,q)=1}\Big|\vartheta(x;q,a) - \frac{\vartheta(x)}{\varphi(q)}\Big| \ll_A \frac{x}{(\log x)^A}\qquad (x > 2).$$
--
--   _Role:_ the other direction of the equivalence of the $\pi$ and $\vartheta$ forms.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Equivalence.lean#L405-L450

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.ehLevelTheta_of_ehLevel {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1)
    (h : EHLevel θ') : EHLevelTheta θ := by sorry
