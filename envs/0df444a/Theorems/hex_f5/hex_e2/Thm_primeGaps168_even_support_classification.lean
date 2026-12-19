-- Prove2me | Theorems.hex_f5.hex_e2.Thm_primeGaps168_even_support_classification
-- name    : primeGaps168_even_support_classification
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:53:31.321406+00:00
-- url     : https://prove2.me/theorems/f5e2bb34-2e21-588a-8785-8d6dd682eeab
-- title:
--   Classifying subset sums on the even-factor support of the prime gap sieve
-- statement:
--   Let $m\ge 2$ be an integer and $a,l$ real numbers with $l\ge0$, $a<(m+1)l$ and $2m(a-(m-1)l)<1$. Take $2m$ real coordinates, each at least $l$, with total one. Assume that for each subset of indices its sum is either below $a$ or above $1-a$.
--
--   There is an index $i$ of a largest coordinate such that a subset has sum below $a$ exactly when it contains fewer than $m$ elements or it has size $m$ and omits $i$. Moreover,
--   $$m(1-z_i)<(2m-1)a.$$
--   This applies to the six-factor case of row 11 and the eight-factor case of row 16.
-- source:
--   Derived lemma for Xinrui Li, PrimeGaps168, Appendix B, entries (11,4) and (16,6). See https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/src/Target168GateAuditLabelsPnt.lean#L43-L45 and https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/certificates/cells.tsv

import Mathlib
open Finset

theorem primeGaps168_even_support_classification (m : ℕ) (hm : 2 ≤ m) (a l : ℝ)
    (hl : 0 ≤ l) (hlarge : a < ((m+1 : ℕ) : ℝ) * l)
    (hmax : (2*(m:ℝ)) * (a - ((m-1 : ℕ) : ℝ) * l) < 1)
    (z : Fin (2*m) → ℝ) (hz : ∑ i, z i = 1) (hfloor : ∀ i, l ≤ z i)
    (hs : ∀ D : Finset (Fin (2*m)), (∑ i ∈ D, z i) < a ∨ 1-a < ∑ i ∈ D, z i) :
    ∃ i, (∀ j, z j ≤ z i) ∧
      (∀ D : Finset (Fin (2*m)), (∑ j ∈ D, z j) < a ↔
        D.card < m ∨ (D.card = m ∧ i ∉ D)) ∧
      (m:ℝ) * (1-z i) < ((2*m-1 : ℕ) : ℝ) * a := by sorry
