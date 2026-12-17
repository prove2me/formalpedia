-- Prove2me | Theorems.hex_e7.hex_96.Thm_Sublemma_MO_mo_485549
-- name    : Sublemma.MO.mo_485549
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:17.455256+00:00
-- url     : https://prove2.me/theorems/e7964a4a-7353-5df4-bd97-12723dd025b6
-- title:
--   The number 0.7 07 077 0777 ... is not normal in base 10^n
-- statement:
--   # The number 0.7 07 077 0777 ... is not normal in base 10^n
--
--   Source: https://mathoverflow.net/questions/485549
--   Credit: @zarnab222-dev
--
--   The question considers the number 0.7 07 077 0777 ... and states: This number is clearly not
--   normal in bases 10^n for all integers n >= 1. This file states exactly that. The decimal digits
--   are a 0 = 7 and then blocks 0 7...7 with k - 1 sevens for k = 2, 3, ...; so the digit at
--   position j (counted from 0 after the decimal point) is 0 when j = k (k - 1) / 2 for some k >= 2
--   and 7 otherwise. The number is the sum of digit j / 10^(j+1). The base b digit at position i
--   is floor(x b^(i+1)) mod b, and normality in base b (Borel) means that for every length k and
--   every word w of k base b digits, the proportion of positions i < N at which w occurs (overlaps
--   allowed) tends to b^(-k).
-- source:
--   https://mathoverflow.net/questions/485549

import Mathlib
import Definitions.hex_aa.hex_53.Def_Sublemma_Rem_mo_485549

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_485549 : ∀ n : ℕ, 1 ≤ n → ¬ IsNormalIn (10 ^ n) x := by sorry
end Sublemma.MO
