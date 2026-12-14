-- Prove2me | Theorems.hex_fa.hex_7f.Thm_BoundedPrimeGap_zhangLemma11_weil_kloosterman
-- name    : BoundedPrimeGap.zhangLemma11_weil_kloosterman
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T15:35:29.532162+00:00
-- url     : https://prove2.me/theorems/fa7fd8fd-2044-55d9-9ff3-9afe73e01b96
-- title:
--   Zhang Lemma 11: Weil bound for incomplete Kloosterman-type phase sums
-- statement:
--   Zhang (2014), Lemma 11 (§3, (3.9)): for squarefree d1, d2 and any c1, c2, l,
--   | sum_{n<=N, (n,d1)=1, (n+l,d2)=1} e(c1 nbar/d1 + c2 (n+l)bar/d2) |
--   << (d1 d2)^{1/2+eps} + (c1,d1)(c2,d2)(d1,d2)^2 N/(d1 d2).
--   Takes as explicit proved parameters ZMod.kloosterman_sum_crt and
--   DivisorSums.sum_sqrt_gcd_div_le_log_two_mul. The decisive Weil t^{1/2+eps}
--   step (platform only has t^{3/4}) is the genuine Open content.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface

import Definitions.hex_0e.hex_80.Def_ZhangTypeI_II_Interface
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhangLemma11_weil_kloosterman
    (hCRT : ∀ {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂] {α β : ℤ},
        α * c₂ + β * c₁ = 1 → ∀ (m r : ℤ),
        ∑ x : (ZMod (c₁ * c₂))ˣ, ZMod.stdAddChar ((m : ZMod (c₁ * c₂)) * (x : ZMod (c₁ * c₂)) + (r : ZMod (c₁ * c₂)) * (x : ZMod (c₁ * c₂))⁻¹) =
          (∑ x : (ZMod c₁)ˣ, ZMod.stdAddChar (((α * m : ℤ) : ZMod c₁) * (x : ZMod c₁) + ((α * r : ℤ) : ZMod c₁) * (x : ZMod c₁)⁻¹)) *
          (∑ x : (ZMod c₂)ˣ, ZMod.stdAddChar (((β * m : ℤ) : ZMod c₂) * (x : ZMod c₂) + ((β * r : ℤ) : ZMod c₂) * (x : ZMod c₂)⁻¹)))
    (hGcd : ∀ (n : ℕ), n ≠ 0 →
        ∑ s ∈ Finset.Icc 1 n, Real.sqrt (Nat.gcd n s : ℝ) / s ≤
          (Real.log 2)⁻¹ * (n.divisors.card : ℝ) * Real.log (2 * n))
    (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ (d1 d2 c1 c2 l N : ℕ),
      d1.Coprime d2 → d1 ≠ 0 → d2 ≠ 0 → 1 ≤ N → N ≤ x →
      ‖∑ n ∈ Finset.Icc 1 N,
          (if Nat.Coprime n d1 ∧ Nat.Coprime (n + l) d2 then klPhase d1 d2 c1 c2 l n else 0)‖
      ≤ (d1 : ℝ) ^ ((1 : ℝ) / 2 + ε) * (d2 : ℝ) ^ ((1 : ℝ) / 2 + ε)
        + (Nat.gcd c1 d1 : ℝ) * (Nat.gcd c2 d2 : ℝ) * (Nat.gcd d1 d2 : ℝ) ^ 2 *
            (N : ℝ) / (d1 : ℝ) / (d2 : ℝ)
      + (x : ℝ) / (Real.log x) ^ (100 * A) := by
  sorry

end BoundedPrimeGap
