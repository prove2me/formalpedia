-- Prove2me | Theorems.hex_f7.hex_ca.Thm_PrimeGap186_trial_montgomery_product
-- name    : PrimeGap186.trial_montgomery_product
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:21:18.71961+00:00
-- url     : https://prove2.me/theorems/f7ca04b7-8fe6-520d-9d28-857b2a6df0ae
-- title:
--   Bounded 64-bit Montgomery multiplication for the seven prime gap moduli
-- statement:
--   For every modulus in the seven-transform calculation and every pair of reduced inputs, the six wrapped inverse updates yield a Montgomery reduction with exact division by 2^64. The product and adjusted sum fit in 128 bits, the quotient fits in 64 bits, and the reduced result times 2^64 agrees with the original product modulo the modulus.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_montgomery_product (p a b : ℕ) (h : p ∈ ([2305843009211596801,2305843009210023937,2305843009208713217,2305843009202159617,2305843009200586753,2305843009196916737,2305843009195868161] : List ℕ)) (ha : a < p) (hb : b < p) :
    let R : ℕ := 2^64
    let step := fun z : ℕ => z * ((R+2-(z*p)%R)%R) % R
    let inv := (R - step^[6] 1) % R
    let v := a*b
    let q := ((v%R)*inv)%R
    let t := v+q*p
    let s := t/R
    let out := if s < p then s else s-p
    v < R*R ∧ t < R*R ∧ s < R ∧ R ∣ t ∧
      out < p ∧ out*R ≡ a*b [MOD p] := by sorry

end PrimeGap186
