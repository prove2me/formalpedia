-- Prove2me | Theorems.hex_e0.hex_bf.Thm_PowerOfDUniversality_Diffusion_corollary_3_3_rule
-- name    : PowerOfDUniversality.Diffusion.corollary_3_3_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:16:40.902987+00:00
-- url     : https://prove2.me/theorems/e0bf6851-3f05-594c-aa1a-9a357e62494a
-- title:
--   Corollary 3.3: CJSQ$(n)$ is sandwiched between JSQ and MJSQ$(n)$
-- statement:
--   Consider three S-coupled systems with $N$ servers and buffer $b\in\mathbb N\cup\{\infty\}$, driven by the same events: the ordinary JSQ policy, any scheme from the class CJSQ$(n)$ (which sends each task to one of the $n+1$ lowest ordered servers), and MJSQ$(n)$ (which sends every task to the $(n+1)$-th ordered server). Write $Q^\Pi_i$ for the number of servers with at least $i$ tasks and $L^\Pi$ for the number of discarded tasks under scheme $\Pi$. At every arrival the chosen ordered positions satisfy
--   $$1\le n_{\mathrm{JSQ}}\le n_{\mathrm{CJSQ}}\le n_{\mathrm{MJSQ}}\le N,$$
--   and departures occur at the same ordered position in all three systems.
--
--   **Corollary 3.3.** Suppose that at time $0$
--   $$\sum_{i\ge m}Q_i^{\mathrm{JSQ}}\le\sum_{i\ge m}Q_i^{\mathrm{CJSQ}}\le\sum_{i\ge m}Q_i^{\mathrm{MJSQ}}\qquad\text{for all }m\ge1 .$$
--   Then throughout the sample path, for every $m\ge1$,
--   1. $\displaystyle Q_m^{\mathrm{CJSQ}}\ge\sum_{i\ge m}Q_i^{\mathrm{JSQ}}-\sum_{i\ge m+1}Q_i^{\mathrm{MJSQ}}+L^{\mathrm{JSQ}}-L^{\mathrm{MJSQ}}$,
--   2. $\displaystyle Q_m^{\mathrm{CJSQ}}\le\sum_{i\ge m}Q_i^{\mathrm{MJSQ}}-\sum_{i\ge m+1}Q_i^{\mathrm{JSQ}}+L^{\mathrm{MJSQ}}-L^{\mathrm{JSQ}}$.
--
--   These bounds sandwich every scheme of the class CJSQ$(n)$ between JSQ and MJSQ$(n)$. They are the comparison used in Claim (ii) of the proof of Proposition 5.1: when MJSQ$(n(N))$ and JSQ have the same diffusion limit and overflow is negligible, every CJSQ$(n(N))$ scheme has that limit too.
--
--   **Formalization Note** The three systems run the mark-based rules `posJ`, `posC`, `posM` on common marks (`stateAfterRule`), and $L$ is `lossAfterRule`. The statement holds after any number $n$ of events, under the hypothesis that the rules are ordered at the first $n$ events. Tails are finite sums over $m\le i<K$ for any $K$ beyond the supports, and the inequalities are stated in $\mathbb Z$.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, §3.2, pp. 13-14, Proposition 3.2 and Corollary 3.3 (items (i) and (ii))

import Mathlib
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Corollary 3.3** (Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2,
pp. 13–14), pathwise form in the uniformized construction. Three S-coupled systems with `N`
servers and buffer `b` are driven by the same marks `M` under the rules `posJ` (e.g. JSQ),
`posC` (a scheme of the class CJSQ(n)) and `posM` (e.g. MJSQ(n)), with
`1 ≤ posJ ≤ posC ≤ posM ≤ N` at every arrival among the first `n` events and departures at
positions in `{1, …, N}`. If the tail orderings `∑_{i ≥ m} Q^J_i ≤ ∑_{i ≥ m} Q^C_i ≤ ∑_{i ≥ m} Q^M_i`
hold at time `0`, then after `n` events, for every `m ≥ 1`,
`∑_{i ≥ m} Q^J_i − ∑_{i ≥ m+1} Q^M_i + L^J − L^M ≤ Q^C_m ≤ ∑_{i ≥ m} Q^M_i − ∑_{i ≥ m+1} Q^J_i + L^M − L^J`.
Tails are sums over `[m, K)` with `K` beyond the supports. -/
theorem corollary_3_3_rule (b : ℕ∞) (N : ℕ) (posJ posC posM : Mark → ℕ) (QJ QC QM : ℕ → ℕ)
    (hJ : IsOccupancy N b QJ) (hC : IsOccupancy N b QC) (hMJ : IsOccupancy N b QM)
    (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ posJ (M r) ∧ posJ (M r) ≤ posC (M r) ∧
        posC (M r) ≤ posM (M r) ∧ posM (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N))
    (h0JC : ∀ m K, 1 ≤ m → (∀ i, K ≤ i → QJ i = 0 ∧ QC i = 0) →
      ∑ i ∈ Finset.Ico m K, QJ i ≤ ∑ i ∈ Finset.Ico m K, QC i)
    (h0CM : ∀ m K, 1 ≤ m → (∀ i, K ≤ i → QC i = 0 ∧ QM i = 0) →
      ∑ i ∈ Finset.Ico m K, QC i ≤ ∑ i ∈ Finset.Ico m K, QM i)
    (m K : ℕ) (hm : 1 ≤ m)
    (hK : ∀ i, K ≤ i → stateAfterRule b N posJ QJ M n i = 0 ∧
      stateAfterRule b N posC QC M n i = 0 ∧ stateAfterRule b N posM QM M n i = 0) :
    (∑ i ∈ Finset.Ico m K, (stateAfterRule b N posJ QJ M n i : ℤ)) -
        ∑ i ∈ Finset.Ico (m + 1) K, (stateAfterRule b N posM QM M n i : ℤ) +
        lossAfterRule b N posJ QJ M n - lossAfterRule b N posM QM M n ≤
      stateAfterRule b N posC QC M n m ∧
    (stateAfterRule b N posC QC M n m : ℤ) ≤
      (∑ i ∈ Finset.Ico m K, (stateAfterRule b N posM QM M n i : ℤ)) -
        ∑ i ∈ Finset.Ico (m + 1) K, (stateAfterRule b N posJ QJ M n i : ℤ) +
        lossAfterRule b N posM QM M n - lossAfterRule b N posJ QJ M n := by
  sorry

end PowerOfDUniversality.Diffusion
