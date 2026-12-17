-- Prove2me | Theorems.hex_ea.hex_31.Thm_EqTransfers_lemma_6_4
-- name    : EqTransfers.lemma_6_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:39.040126+00:00
-- url     : https://prove2.me/theorems/ea3115a8-a084-5b8c-af27-dd2ca962c84b
-- title:
--   Lemma 6.4 — the Nash gap of π is at most 18β‖µ − π‖ for the Moreau-envelope maximizer µ
-- statement:
--   In a polymatrix game, let $\beta=NA$, $\pi$ a profile and $\mu=\arg\max_{\mu'\in\times_i\Delta_{A_i}}\big(SW(\mu')-2\beta\|\mu'-\pi\|^2\big)$. Then for every player $i$ and every $\hat\pi_i\in\Delta_{A_i}$,
--   $$\langle\nabla_iSW(\pi),\hat\pi_i-\pi_i\rangle\le18\beta\|\mu-\pi\|.$$
--
--   Differences from the source:
--   - reading: polymatrix neighbour sets N(i) (p. 6), not said to exclude i → IsPolymatrix requires i ∉ N(i); reason: U_{i,j} is the two-player game between i and a neighbour j (p. 6), so j ≠ i
--   - encoding: µ = argmax (SW(µ′) − 2β‖µ′ − π‖²); max over (i, π̂_i) → any profile µ maximizing SW(µ′) − 2β‖µ′ − π‖²; the bound for every i and lottery π̂_i; reason: the maximizer is unique (strong concavity), so this is the paper's µ
--   - encoding: ∇SW of SW : ×Δ_{A_i} → [0,N] → gradSW, the Fréchet gradient of the multilinear polynomial (3.1) on all of ×ℝ^{A_i}; reason: the gradient of Lemma B.2; the statement is unchanged by adding a constant to a player's block, so any extension gives the same claim
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 6.4, p. 19

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Lemma 6.4** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Lemma 6.4, p. 19). For any strategy profile `π`, let
`µ = argmax_{µ' ∈ ×_i Δ_{A_i}} (SW(µ') − 2β‖µ' − π‖²)`. Then
`max_{i, π̂_i ∈ Δ_{A_i}} ⟨∇_i SW(π), π̂_i − π_i⟩ ≤ 18β‖µ − π‖`, with `β = NA`.

**Formalization Note.** Polymatrix game (Lemma 5.7's setting). `µ` is any maximizer over
profiles (the maximizer is unique by strong concavity, so this is the paper's `argmax`); the
maximum over `(i, π̂_i)` is "for every `i` and every lottery `π̂_i`"; `∇_i SW` is the `i`-th block
of the genuine gradient `gradSW`; norms are Euclidean. -/
theorem lemma_6_4 (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (μ : ∀ i, S i → ℝ)
    (hμ : AGT.IsMixedProfile μ)
    (hmax : ∀ μ' : ∀ i, S i → ℝ, AGT.IsMixedProfile μ' →
      socialWelfare u μ' - 2 * ((N : ℝ) * (maxActions S : ℝ)) * sqNorm (μ' - π) ≤
        socialWelfare u μ - 2 * ((N : ℝ) * (maxActions S : ℝ)) * sqNorm (μ - π)) :
    ∀ i (q : S i → ℝ), AGT.IsLottery q →
      ∑ a, gradSW u π i a * (q a - π i a) ≤
        18 * ((N : ℝ) * (maxActions S : ℝ)) * eNorm (μ - π) := by sorry

end EqTransfers
