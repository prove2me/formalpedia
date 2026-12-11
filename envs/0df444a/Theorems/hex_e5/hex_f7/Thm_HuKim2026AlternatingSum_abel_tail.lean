-- Prove2me | Theorems.hex_e5.hex_f7.Thm_HuKim2026AlternatingSum_abel_tail
-- name    : HuKim2026AlternatingSum.abel_tail
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:52:31.80984+00:00
-- url     : https://prove2.me/theorems/e5f763f7-95e0-5668-8248-f7088d63173c
-- title:
--   Section 3: for odd m the tail has Abel sum -g(m)/2
-- statement:
--   For odd m, the tail sum over k >= m of (-1)^k f(k) z^k tends to -g(m)/2 as z tends to 1 from below.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 3

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem abel_tail (f : ℚ[X]) (m : ℕ) (hm : Odd m) :
    Tendsto (fun z : ℝ => ∑' k : ℕ, (-1 : ℝ) ^ (k + m) * ((f.eval ((k + m : ℕ) : ℚ) : ℚ) : ℝ) *
      z ^ (k + m)) (𝓝[Set.Ioo 0 1] 1) (𝓝 (-(((avgInv f).eval (m : ℚ) : ℚ) : ℝ) / 2)) := by
  sorry

end HuKim2026AlternatingSum
