-- Prove2me | Theorems.hex_e4.hex_97.Thm_SelDisclosure_proposition_11
-- name    : SelDisclosure.proposition_11
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:38.431483+00:00
-- url     : https://prove2.me/theorems/e497ad06-7ace-5a04-b318-7bcd58d7e4fe
-- title:
--   Proposition 11 — merging outcomes outside S* leaves the imitation outcome unchanged
-- statement:
--   **Proposition 11 (Merging).** Let $\mathcal E^*=(\mathcal D^*,\{f^*_j\})$ and $S^*=\bigcup_{j<k}\arg\max_d f^*_k(d)/f^*_j(d)$. Merging all outcomes in $\mathcal D^*\setminus S^*$ into a single outcome does not change the imitation equilibrium outcome: in otherwise identical main-text games, $\hat u_j(\mu)$ is the same under $\mathcal E^*$ and under the merged experiment for all $\mu\in[0,1]$ and all $j$.
--
--   Differences from the source:
--   - encoding: merging all outcomes in 𝒟* \ S* → the experiment on `Option S*` with f(some s) = f*(s) and f(none) = Σ_{d∉S*} f*(d); reason: one merged outcome, as the sentence after the proposition describes; if 𝒟* \ S* is empty the merged outcome has probability zero and changes no r_j(k)
--   - encoding: outcome û_j(μ) = u_σ(μ f_j) for μ f_j ∈ 𝒯 (types as datasets) → `uhat G β j μ` for `μ ∈ [0,1]` and every state index `j`; reason: types are encoded as pairs (μ, j), since distinct states can share a dataset
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Proposition 11, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_42.hex_49.Def_SelDisclosure_Splinters

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

open Classical in
/-- **Proposition 11** (Merging; Gao, arXiv:2204.07191v3, Proposition 11, p. 22 (PDF 23)).
For an experiment `E* = (𝒟*, {f*_j})` with `S* = ⋃_{j<k} argmax_d f*_k(d)/f*_j(d)`, merging all
outcomes of `𝒟* \ S*` into one outcome does not change the imitation equilibrium outcome: if the
main-text game `G'` has the outcome space `S* ∪ {merged}` and generating distributions obtained
from `G` by that merge, and is otherwise identical to `G`, then `û'_j(μ) = û_j(μ)` for all
`μ ∈ [0,1]` and `j`. -/
theorem proposition_11 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (G' : Game J (Option (pairArgmaxSet G.f)))
    (hθ : G'.θ = G.θ) (hp : G'.prior = G.prior) (hg : G'.g = G.g)
    (hf : ∀ j o, G'.f j o = mergeOutside G.f (pairArgmaxSet G.f) j o)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (Option (pairArgmaxSet G.f) → ℝ))
    (β' : (Option (pairArgmaxSet G.f) → ℝ) → Fin J → ℝ) (hσ' : IsImitationEq G' σ' β') :
    ∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, uhat G β j μ = uhat G' β' j μ := by sorry

end SelDisclosure
