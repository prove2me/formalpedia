-- Prove2me | Theorems.hex_f6.hex_94.Thm_PiNormality_SmoothDenominators_covering
-- name    : PiNormality.SmoothDenominators.covering
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:33:42.279608+00:00
-- url     : https://prove2.me/theorems/f69430f3-7d07-5e10-965d-c5546aaf25d8
-- title:
--   Covering a product from a finite set by a power with bounded base
-- statement:
--   Write $q=\prod_{i\in S}i^{e_i}$, $P=\prod_{i\in S}i$, and $L=\sum_{i\in S}e_i$, with each $i\ge2$. Given a positive integer $K$, put $m=\lfloor L/K\rfloor+1$. Some positive integer $B\le P^K$ satisfies $q\mid B^m$, $B^m\le qP^m$, and $2^L\le q$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchSmoothDenominators.lean#L7-L46

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
open PiNormality.SmoothDenominators

theorem PiNormality.SmoothDenominators.covering {S : Finset ℕ} (ha : ∀ i ∈ S, 2 ≤ i) (e : ℕ → ℕ) {K : ℕ} (hK : 0 < K) :
    let q := ∏ i ∈ S, i ^ e i
    let P := ∏ i ∈ S, i
    let L := ∑ i ∈ S, e i
    let m := L/K + 1
    ∃ B : ℕ, 0 < B ∧ B ≤ P ^ K ∧ q ∣ B ^ m ∧ B ^ m ≤ q * P ^ m ∧ 2 ^ L ≤ q := by sorry
