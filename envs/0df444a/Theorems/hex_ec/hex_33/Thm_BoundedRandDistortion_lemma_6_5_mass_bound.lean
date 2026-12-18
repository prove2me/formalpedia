-- Prove2me | Theorems.hex_ec.hex_33.Thm_BoundedRandDistortion_lemma_6_5_mass_bound
-- name    : BoundedRandDistortion.lemma_6_5_mass_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:11.60736+00:00
-- url     : https://prove2.me/theorems/ec332306-7a65-5811-9045-84a890318dd2
-- title:
--   Lemma 6.5 — mass bound $s_{i\succ J}\le(\frac1{k+1}+\varepsilon)p_J^{-k}$ for RepApx Stable Lotteries
-- statement:
--   Let $k\ge1$ and let $D$ be an $\varepsilon$-RepApx Stable $k$-Lottery. For every $J\subsetneq C$, every $i\in C\setminus J$ with $p_J=P(J)>0$: $s_{i\succ J}\le(\frac1{k+1}+\varepsilon)\,p_J^{-k}$.
--
--   Differences from the source:
--   - reading: ε-RepApx Stable Lottery D_(ε,k)-SL → ε-RepApx Stable k-Lottery with k ≥ 1; reason: the subscript (ε,k) and the bound name k; Stable Lotteries are indexed by k ∈ ℕ+
--   - generalization: ε ∈ (0,1) (Section 6) → every real ε; reason: the proof uses only the second condition of Definition 3.2; it specialises to ε ∈ (0,1)
--   - encoding: J ⊊ C as a hypothesis → no separate hypothesis; reason: J ≠ C follows from i ∈ C ∖ J
-- source:
--   arXiv:2602.08871v2, Lemma 6.5, p. 29 (PDF 31)

import Definitions.hex_7f.hex_39.Def_BoundedRandDistortion_IsRepApxStableKLottery

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 6.5 (PDF p. 31). Let `D` be an `ε`-RepApx Stable `k`-Lottery, `J ⊊ C` and `i ∈ C ∖ J`,
and `p_J = P(J)`. If `p_J > 0` then `s_{i≻J} ≤ (1/(k+1) + ε) p_J^{−k}`. -/
theorem lemma_6_5_mass_bound {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (k : ℕ) (ε : ℝ) (D : C → ℝ)
    (hD : IsRepApxStableKLottery E k ε D) (J : Finset C) (i : C) (hi : i ∉ J)
    (hpJ : 0 < mass D J) :
    sCandSet E i J ≤ (1 / ((k : ℝ) + 1) + ε) * (mass D J ^ k)⁻¹ := by sorry

end BoundedRandDistortion
