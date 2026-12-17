-- Prove2me | Theorems.hex_f7.hex_42.Thm_EqTransfers_lemma_5_9
-- name    : EqTransfers.lemma_5_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:04:31.405164+00:00
-- url     : https://prove2.me/theorems/f7427532-db71-598f-b8b2-9293bd2bf34f
-- title:
--   Lemma 5.9 — along (5.3) the SETE exploitability is at most the potential-game Nash gap
-- statement:
--   Consider (5.3) with any learning rate $\eta>0$. For every timestep $t\ge1$, every player $i$ and $\hat a_i\in A_i$,
--   $$\mathbb E_{a\sim\pi^{(t)}}[U_i(\hat a_i,a_{-i})]-\Big(\mathbb E_{a\sim\pi^{(t)}}[U_i(a)]+\sum_{j\ne i}p^{(t)}_{j\to i}\Big)\le\max_{k,\hat a_k}\sum_{j=1}^N\mathbb E_{a\sim\pi^{(t)}}[U_j(\hat a_k,a_{-k})]-SW(\pi^{(t)}),$$
--   so the maximum of the left side over $(i,\hat a_i)$ is at most the right side.
--
--   Differences from the source:
--   - generalization: Section 5 setting (polymatrix game, utilities in [0,1]) → any finite game with real utilities; reason: the proof (p. 32) only uses the definition of p^(t) and min ≤ value; polymatrix games are instances
--   - encoding: t ∈ [T]; max over (i, â_i) on the left, max over (k, â_k) on the right → every t ≥ 1; the bound for every (i, â_i); ⨆ over pairs ⟨k, â_k⟩; reason: the statement does not depend on T; ⨆ over a finite nonempty type is the maximum
--   - encoding: “η > 0 is the learning rate” (p. 13) → hypothesis 0 < η; reason: standing assumption of (5.3)
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 5.9, p. 15

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE
import Definitions.hex_ca.hex_e2.Def_EqTransfers_PGA

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Lemma 5.9** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Lemma 5.9, p. 15). Consider (5.3). For any timestep `t`,
`max_{i, â_i} [E_{a∼π^(t)}[U_i(â_i, a_{-i})] − (E_{a∼π^(t)}[U_i(a)] + ∑_{j≠i} p^(t)_{j→i})]
 ≤ max_{i, â_i} ∑_{j=1}^N E_{a∼π^(t)}[U_j(â_i, a_{-i})] − SW(π^(t))`.

**Formalization Note.** `π^(t) = pgaIter u η t` for any learning rate `η > 0` and timestep
`t ≥ 1`; `p^(t) = transferPayment u π^(t)`. The left maximum is written as "for every `i` and `â_i`";
the right maximum is `⨆` over the finite nonempty type of pairs `⟨k, â_k⟩`. Stated for every
finite game with real utilities. -/
theorem lemma_5_9 (u : Fin N → (∀ i, S i) → ℝ) (η : ℝ) (hη : 0 < η) (t : ℕ) (ht : 1 ≤ t) :
    ∀ i (c : S i),
      AGT.expectedPayoff u (unilDev (pgaIter u η t) i c) i -
          (AGT.expectedPayoff u (pgaIter u η t) i +
            ∑ j ∈ univ.erase i, transferPayment u (pgaIter u η t) j i) ≤
        ⨆ x : (Σ k, S k),
          ((∑ j, AGT.expectedPayoff u (unilDev (pgaIter u η t) x.1 x.2) j) -
            socialWelfare u (pgaIter u η t)) := by sorry

end EqTransfers
