-- Prove2me | Theorems.hex_f2.hex_78.Thm_BlumeMayle2026_theorem3
-- name    : BlumeMayle2026.theorem3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:28:17.289267+00:00
-- url     : https://prove2.me/theorems/f278d585-c513-547a-bbe5-475eb4070d98
-- title:
--   Theorem 3: jumps at products of three distinct primes
-- statement:
--   Let $h>0$ and let $n$, $n+h$ each be a product of three distinct primes. Then (1) holds iff there are $p,b,c,d,e,f$ with $0<b<c<d<e<f$, $d+e=b+c+f$, $de=bc+bf+cf$, $p,p+b,p+c,p+d,p+e,p+f$ all prime, $n=p(p+d)(p+e)$ and $n+h=(p+b)(p+c)(p+f)$. In this case $h=bcf$; moreover $32\mid h$ and $h\ge320$.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), Theorem 3

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

theorem theorem3 (n h : ℕ) (hh : 0 < h) (hn : IsProdThreeDistinctPrimes n)
    (hnh : IsProdThreeDistinctPrimes (n + h)) :
    (Jump n h ↔ ∃ p b c d e f : ℕ, 0 < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ d + e = b + c + f ∧
      d * e = b * c + b * f + c * f ∧ p.Prime ∧ (p + b).Prime ∧ (p + c).Prime ∧
      (p + d).Prime ∧ (p + e).Prime ∧ (p + f).Prime ∧ n = p * (p + d) * (p + e) ∧
      n + h = (p + b) * (p + c) * (p + f)) ∧
    (∀ p b c d e f : ℕ, d + e = b + c + f → d * e = b * c + b * f + c * f →
      n = p * (p + d) * (p + e) → n + h = (p + b) * (p + c) * (p + f) → h = b * c * f) ∧
    (Jump n h → 32 ∣ h ∧ 320 ≤ h) := by sorry

end BlumeMayle2026
