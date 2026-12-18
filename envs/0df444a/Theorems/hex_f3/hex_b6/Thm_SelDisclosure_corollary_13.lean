-- Prove2me | Theorems.hex_f3.hex_b6.Thm_SelDisclosure_corollary_13
-- name    : SelDisclosure.corollary_13
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:11.168675+00:00
-- url     : https://prove2.me/theorems/f3b6f66e-0f64-5e79-b90f-4d0c425d0d48
-- title:
--   Corollary 13 — J(J−1)/2 + 1 outcomes suffice, and two under MLRP
-- statement:
--   **Corollary 13.** The minimal optimal experiment tracks at most $J(J-1)/2+1$ outcomes: every experiment $\mathcal E^*$ can be merged into one with at most $J(J-1)/2+1$ outcomes without changing the imitation equilibrium outcome. Furthermore, if $\mathcal D^*$ satisfies MLRP with respect to $\{f^*_j\}$, then a binary outcome space suffices.
--
--   Differences from the source:
--   - reading: the minimal optimal experiment tracks at most J(J−1)/2 + 1 outcomes → there is a merge π : 𝒟* → Fin n with n ≤ J(J−1)/2 + 1 such that every otherwise identical main-text game with the merged experiment has the same imitation equilibrium outcome; reason: the count is for an experiment keeping one maximizer of f*_k/f*_j per pair j < k plus one merged outcome; with ties S* itself can exceed J(J−1)/2 outcomes (map note on cor-13), and by Proposition 2 only the r_j(k) matter
--   - encoding: 𝒟* satisfies MLRP → for some linear order on 𝒟*, `MLRP` holds; reason: the source fixes an ordering of 𝒟* for MLRP
--   - encoding: outcome û_j(μ) = u_σ(μ f_j) for μ f_j ∈ 𝒯 (types as datasets) → `uhat G β j μ` for `μ ∈ [0,1]` and every state index `j`; reason: types are encoded as pairs (μ, j), since distinct states can share a dataset
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Corollary 13, p. 22 (PDF 23)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_42.hex_49.Def_SelDisclosure_Splinters

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Corollary 13** (Gao, arXiv:2204.07191v3, Corollary 13, p. 22 (PDF 23)). The minimal
optimal experiment tracks at most `J(J−1)/2 + 1` outcomes: for every experiment
`E* = (𝒟*, {f*_j})` there is a merge `π : 𝒟* → Fin n` of its outcomes with
`n ≤ J(J−1)/2 + 1` that leaves the imitation equilibrium outcome unchanged (in every otherwise
identical main-text game). Furthermore, if `𝒟*` satisfies MLRP with respect to `{f*_j}` for a
linear order on `𝒟*`, a binary outcome space suffices: some merge with `n ≤ 2` leaves the
outcome unchanged.

Formalization note: the count is for an experiment that keeps one maximizer of
`f*_k/f*_j` per pair `j < k` (by Proposition 2 only the `r_j(k)` matter); with ties `S*`
itself can exceed `J(J−1)/2` outcomes. -/
theorem corollary_13 {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) :
    (∃ (n : ℕ) (π : D → Fin n), n ≤ J * (J - 1) / 2 + 1 ∧
      ∀ G' : Game J (Fin n), G'.θ = G.θ → G'.prior = G.prior → G'.g = G.g →
        (∀ j i, G'.f j i = ∑ d ∈ Finset.univ.filter (fun d => π d = i), G.f j d) →
        ∀ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ)
          (σ' : Kernel (ℝ × Fin J) (Fin n → ℝ)) (β' : (Fin n → ℝ) → Fin J → ℝ),
          IsImitationEq G σ β → IsImitationEq G' σ' β' →
            ∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, uhat G β j μ = uhat G' β' j μ) ∧
    ∀ ord : LinearOrder D, @MLRP J D ord G.f →
      ∃ (n : ℕ) (π : D → Fin n), n ≤ 2 ∧
        ∀ G' : Game J (Fin n), G'.θ = G.θ → G'.prior = G.prior → G'.g = G.g →
          (∀ j i, G'.f j i = ∑ d ∈ Finset.univ.filter (fun d => π d = i), G.f j d) →
          ∀ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ)
            (σ' : Kernel (ℝ × Fin J) (Fin n → ℝ)) (β' : (Fin n → ℝ) → Fin J → ℝ),
            IsImitationEq G σ β → IsImitationEq G' σ' β' →
              ∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, uhat G β j μ = uhat G' β' j μ := by sorry

end SelDisclosure
