-- Prove2me | Theorems.hex_e2.hex_79.Thm_GeneralSocialAgents_assumption_3_under_smoothing
-- name    : GeneralSocialAgents.assumption_3_under_smoothing
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:57.368292+00:00
-- url     : https://prove2.me/theorems/e2797ac1-d309-5624-bd08-b33a9cab1389
-- title:
--   §4.5 — ε-smoothing yields Assumption 3
-- statement:
--   Let $X$ be finite, $F_x$ a nonempty finite set of $K_x=|F_x|$ feasible actions at each setting $x$ with $P(y\mid x)>0$ only for $y\in F_x$, and $\varepsilon\in(0,1]$. (1) The $\varepsilon$-smoothed pmf of any predictive pmf $\hat P(\cdot\mid x)$ is $(1-\varepsilon)\hat P(y\mid x)+\varepsilon/K_x$ for $y\in F_x$ and (2) $(1-\varepsilon)\hat P(y\mid x)$ for $y\notin F_x$. (3) It is strictly positive on every feasible action. (4) Any two predictive pmfs that are positive on the feasible actions satisfy Assumption 3 (positivity and finite second moment) for every $\pi$. (5) In particular, any two $\varepsilon$-smoothed predictive pmfs satisfy Assumption 3.
--
--   Differences from the source:
--   - generalization: ε = 0.2 (robustness ε ∈ {0.05, 0.1, 0.3}) → every ε ∈ (0, 1]; reason: the paper's four values are instances; positivity needs only ε > 0
--   - generalization: the two compared models are smoothed (or the unsmoothed cognitive hierarchy model, full support by design) → clause (4): any two predictive pmfs positive on the feasible actions satisfy Assumption 3; clause (5): any two ε-smoothed pmfs do; reason: clause (5) is the printed claim for two smoothed models; clause (4) also covers the comparison with the unsmoothed cognitive hierarchy model (PDF 33)
--   - generalization: predictive distributions over the feasible actions of game s → the model pmf P̂θ(·|s) may put mass off the feasible set; the smoothed pmf is then (1−ε)P̂θ off F_s; reason: specializes to the paper's case, where it is 0 off F_s
--   - reading: "the possible human responses form bounded, discrete distributions" → finitely many settings, a nonempty finite feasible set F_x (K_x = |F_x| ≥ 1) at each setting, and P(y|x) > 0 only for y ∈ F_x; reason: the games of §4.4 have finitely many integer actions and humans choose within the game's range
-- source:
--   arXiv:2508.17407v5, §4.5, p. 33 (PDF 34)

import Definitions.hex_47.hex_4e.Def_GeneralSocialAgents_Lambda
import Definitions.hex_17.hex_7f.Def_GeneralSocialAgents_smoothedPMF

namespace GeneralSocialAgents

open scoped ENNReal NNReal

/-- §4.5, p. 33 (PDF 34): "Smoothing guarantees the first part of Assumption 3, and the possible
human responses form bounded, discrete distributions—so the required second-moment condition is
satisfied."
Finitely many settings; at each setting `x` a nonempty finite set `F x` of `K_x = |F x| ≥ 1`
feasible actions carrying every human response (`P(y|x) > 0 → y ∈ F x`); `ε ∈ (0, 1]`.
(1) The smoothed pmf is `(1 − ε) P̂(y|x) + ε/K_x` on `F x` and (2) `(1 − ε) P̂(y|x)` off it.
(3) It is positive on every feasible action. (4) Any two predictive pmfs that are positive on
the feasible actions satisfy Assumption 3. (5) In particular any two ε-smoothed predictive pmfs
satisfy Assumption 3. -/
theorem assumption_3_under_smoothing
    {X Y : Type*} [Fintype X] (π : PMF X) (P : X → PMF Y) (F : X → Finset Y)
    (hF : ∀ x, (F x).Nonempty) (hPF : ∀ x y, 0 < P x y → y ∈ F x)
    (ε : ℝ≥0) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ (Q : X → PMF Y) x y, y ∈ F x →
      smoothedPMF ε hε1 (F x) (hF x) (Q x) y = (1 - ε) * Q x y + ε / (F x).card) ∧
    (∀ (Q : X → PMF Y) x y, y ∉ F x →
      smoothedPMF ε hε1 (F x) (hF x) (Q x) y = (1 - ε) * Q x y) ∧
    (∀ (Q : X → PMF Y) x y, y ∈ F x → 0 < smoothedPMF ε hε1 (F x) (hF x) (Q x) y) ∧
    (∀ R₁ R₂ : X → PMF Y, (∀ x y, y ∈ F x → 0 < R₁ x y ∧ 0 < R₂ x y) →
      Assumption3 π P R₁ R₂) ∧
    (∀ Q₁ Q₂ : X → PMF Y, Assumption3 π P
      (fun x => smoothedPMF ε hε1 (F x) (hF x) (Q₁ x))
      (fun x => smoothedPMF ε hε1 (F x) (hF x) (Q₂ x))) := by sorry

end GeneralSocialAgents
