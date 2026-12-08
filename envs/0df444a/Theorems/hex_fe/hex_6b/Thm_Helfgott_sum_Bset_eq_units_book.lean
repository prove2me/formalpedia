-- Prove2me | Theorems.hex_fe.hex_6b.Thm_Helfgott_sum_Bset_eq_units_book
-- name    : Helfgott.sum_Bset_eq_units_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T08:20:30.339808+00:00
-- url     : https://prove2.me/theorems/fe6bb4ab-5f9c-5710-bae6-e07ae63a7a17
-- title:
--   Sum over Bset equals sum over units of ZMod (book form)
-- statement:
--   把 Bset q（即 {1 ≤ b < q : gcd(b,q)=1}）上的求和改写成 ZMod q 的单位群上的求和：Σ_{b∈Bset q} F(b/q+β) = Σ_{b∈(ZMod q)⁎} F(↑b.val/q+β)。这是模 q 单位与 ZMod q 单位群之间的指标替换，是后续用特征正交性展开弧质量的第一步。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/LargeSieveProof.lean, theorem sum_Bset_eq_units (line 126)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem sum_Bset_eq_units_book {q : ℕ} [NeZero q] (F : ℝ → ℝ) (β : ℝ) :
    ∑ b ∈ Bset q, F ((b : ℝ) / (q : ℝ) + β) = ∑ b ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, F ((b.val : ℝ) / (q : ℝ) + β) := by
  sorry

end Helfgott
