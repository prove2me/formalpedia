-- Prove2me | Theorems.hex_f4.hex_af.Thm_EqualPay_lemma_5_7
-- name    : EqualPay.lemma_5_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:40.619724+00:00
-- url     : https://prove2.me/theorems/f4af7d54-ac9a-5723-8c87-2aa3806da11b
-- title:
--   Lemma 5.7 (corrected: n ≥ 3) — Algorithm 3 has 2h + 1 ≤ 33 ln n/ln ln n buckets
-- statement:
--   For every $n\ge3$, every input $(\alpha^\star,S^\star)$ of Algorithm 3 and every run returning in line 17, the number $h$ of middle buckets satisfies $2h+1\le33\ln n/\ln\ln n$.
--
--   Differences from the source:
--   - correction: every n → n ≥ 3; reason: for n = 2, ln ln 2 < 0 makes the right side negative while 2h + 1 ≥ 1 (e.g. α⋆ = 0, S⋆ = ∅); for n = 1 the right side is 0 (ln 1 = 0). The proof needs ln ln n > 0. Excluded: n ∈ {1, 2}
--   - encoding: the output of Algorithm 3 → every run of the relation IsAlg3Run (all ties and arbitrary choices quantified); reason: the paper breaks ties arbitrarily; a statement about every run is a statement about every implementation
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 5.7, p. 25 (proof pp. 25–26)

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_e0.hex_be.Def_EqualPay_Alg3

set_option autoImplicit false

namespace EqualPay

/-- **Lemma 5.7** (arXiv:2601.15478v2, p. 25; proof pp. 25–26). The number of buckets in line 14 of Algorithm 3 is
`2h + 1 ≤ 33 · ln n/ln ln n`.

**Formalization Note** For every input `(α⋆, S⋆)` (a contract with `Σ α⋆ < 1`, `S⋆ ∈ NE(α⋆)`) and every run that
reaches line 7 (returns in line 17); `h` is the number of middle buckets `B_1, …, B_h` built from the run's
ordering. `n ≥ 3` (declared boundary: for `n ≤ 2`, `ln ln n ≤ 0` or is undefined). -/
theorem lemma_5_7 {n m : ℕ} (hn : 3 ≤ n) (I : Instance n m) (hI : I.IsValid)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (hsum : ∑ i, αs i < 1) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss)
    (tr : Alg3Trace n) (htr : IsAlg3Run I αs Ss tr) (hline : tr.large = none) :
    (2 * (numMiddle (smallAgents I αs Ss) αs tr.ord : ℝ) + 1) ≤ 33 * Real.log n / Real.log (Real.log n) := by sorry

end EqualPay
