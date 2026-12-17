-- Prove2me | Theorems.hex_fc.hex_32.Thm_EqTransfers_lemma_5_3
-- name    : EqTransfers.lemma_5_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:29.544562+00:00
-- url     : https://prove2.me/theorems/fc32ed8b-ed75-5a06-976c-45b849892fb7
-- title:
--   Lemma 5.3 — the potential-game Nash gap is at most (3/λ)‖Proj(π + λ∇SW(π)) − π‖
-- statement:
--   In a finite game with utilities in $[0,1]$, let $\pi$ be a profile, $0<\lambda\le1/(NA)$ and $\pi'=\mathrm{Proj}_{\times_i\Delta_{A_i}}(\pi+\lambda\nabla SW(\pi))$. Then for every player $i$ and $\hat a_i\in A_i$,
--   $$\sum_{j=1}^N\mathbb E_{a\sim\pi}[U_j(\hat a_i,a_{-i})]-SW(\pi)\le\frac3\lambda\sqrt{\sum_{j=1}^N\|\pi'_j-\pi_j\|^2}.$$
--
--   Differences from the source:
--   - generalization: Section 5 setting (polymatrix game) → any finite game with utilities in [0,1]; reason: the proof (p. 28) uses only Lemmas B.2 and 5.8 and that each coordinate of ∇_iSW(π) lies in [0, N]; polymatrix games are instances
--   - encoding: π′ = Proj(π + λ∇SW(π)), max over (i, â_i) → every profile π′ with IsProfileProj π′ (π + λ • gradSW u π); the bound for every i and â_i; reason: the projection is the unique minimizer; max over a finite set
--   - encoding: ∇SW of SW : ×Δ_{A_i} → [0,N] → gradSW, the Fréchet gradient of the multilinear polynomial (3.1) on all of ×ℝ^{A_i}; reason: the gradient of Lemma B.2; the statement is unchanged by adding a constant to a player's block, so any extension gives the same claim
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 5.3, p. 12

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Lemma 5.3** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Lemma 5.3, p. 12). For any strategy profile `π` and any `0 < λ ≤ 1/(NA)`,
let `π' = Proj_{×_i Δ_{A_i}}(π + λ∇SW(π))`. Then
`max_{i, â_i} ∑_{j=1}^N E_{a∼π}[U_j(â_i, a_{-i})] − SW(π) ≤ (3/λ)√(∑_j ‖π'_j − π_j‖²)`.

**Formalization Note.** `π'` is any (hence the unique) profile minimizing the Euclidean distance
to `π + λ∇SW(π)` (`IsProfileProj`); `∇SW` is the genuine gradient `gradSW`; the maximum over
`(i, â_i)` is "for every `i` and `â_i`". Stated for every finite game with utilities in `[0,1]`
(the polymatrix structure of Section 5 is not needed). -/
theorem lemma_5_3 (u : Fin N → (∀ i, S i) → ℝ) (hU : IsUnitGame u)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (lam : ℝ) (hlam0 : 0 < lam)
    (hlam : lam ≤ 1 / ((N : ℝ) * (maxActions S : ℝ)))
    (π' : ∀ i, S i → ℝ) (hπ' : IsProfileProj π' (π + lam • gradSW u π)) :
    ∀ i (c : S i), (∑ j, AGT.expectedPayoff u (unilDev π i c) j) - socialWelfare u π ≤
      3 / lam * Real.sqrt (∑ j, blockSqNorm (π' j - π j)) := by sorry

end EqTransfers
