-- Prove2me | Theorems.hex_dd.hex_5c.Thm_MultidimBFM_lemma_4_2
-- name    : MultidimBFM.lemma_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:23:36.154483+00:00
-- url     : https://prove2.me/theorems/dd5cd83c-c413-582b-9a1a-e1fc839998aa
-- title:
--   Lemma 4.2 — random-partitioning lemma: both halves keep g₋₁(S)/4 with probability ≥ 1/2
-- statement:
--   Let $g:2^U\to\mathbb R_+$ be subadditive (and normalized), $g_{-1}(S)=\min_{i\in[k]}g(S-G_i)$. For every $S\subseteq U$, with $S_j=S\cap U_j$ for the uniformly random split and $\Omega=\{g(S_2),g(S_1)\ge g_{-1}(S)/4\}$: (a) $\Pr[\Omega]\ge1/2$; (b) $\Pr\big[\{g(S_2)\ge g(S)/2,\ g(S_2)\ge g(S_1)\}\cap\Omega\big]\ge1/4$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - reading: g : 2^U → ℝ₊ subadditive → additionally g(∅) = 0; reason: the standing normalization of p. 10 ("we will always assume that v is normalized"); g plays the role of a valuation
--   - encoding: probability over the random partition (each player independently in N₁ or N₂ with probability 1/2) → splitProb: the number of splits ω : Fin k → Bool with the property divided by 2^k; reason: the same uniform distribution
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Lemma 4.2, p. 16, PDF 17

import Mathlib
import Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition

namespace MultidimBFM

/-- **Lemma 4.2** (Random-partitioning lemma; Neogi, Pashkovich and Swamy, Multidimensional
Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Lemma 4.2, p. 16, PDF 17). Let
`g : 2^U → ℝ₊` be subadditive and `g_{-1}(S) := min_{i ∈ [k]} g(S − G_i)`. For any `S ⊆ U`, with
`S_j = S ∩ U_j` and `Ω = {g(S₂), g(S₁) ≥ g_{-1}(S)/4}`: (a) `Pr[Ω] ≥ 1/2`, and
(b) `Pr[{g(S₂) ≥ g(S)/2, g(S₂) ≥ g(S₁)} ∩ Ω] ≥ 1/4`.

**Formalization Note.** The probability is over the uniformly random split of the `k ≥ 1`
players (`splitProb`). `g(∅) = 0` is the paper's standing normalization (p. 10). -/
theorem lemma_4_2 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ)
    (hg0 : g ∅ = 0) (hgnn : ∀ S, 0 ≤ g S) (hsub : IsSubadditive g) (S : Finset (Fin n)) :
    1 / 2 ≤ splitProb (fun ω => vMinusOne owner g S / 4 ≤ g (S ∩ U2 owner ω) ∧
        vMinusOne owner g S / 4 ≤ g (S ∩ U1 owner ω)) ∧
      1 / 4 ≤ splitProb (fun ω => g S / 2 ≤ g (S ∩ U2 owner ω) ∧
        g (S ∩ U1 owner ω) ≤ g (S ∩ U2 owner ω) ∧
        vMinusOne owner g S / 4 ≤ g (S ∩ U2 owner ω) ∧
        vMinusOne owner g S / 4 ≤ g (S ∩ U1 owner ω)) := by sorry

end MultidimBFM
