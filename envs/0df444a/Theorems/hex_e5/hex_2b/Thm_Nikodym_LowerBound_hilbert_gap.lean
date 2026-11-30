-- Prove2me | Theorems.hex_e5.hex_2b.Thm_Nikodym_LowerBound_hilbert_gap
-- name    : Nikodym.LowerBound.hilbert_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:33:55.945637+00:00
-- url     : https://prove2.me/theorems/e52bde94-aa7d-5f8c-ada1-80ed571a2191
-- title:
--   Lower Bound: hilbert gap
-- statement:
--   Blueprint C03: the Hilbert gap with all denominators cleared. For a prime `I` of quotient
--   dimension `k = quotDim I ≥ 1` and degree `Δ = degree I`, with `2 ≤ d`, `2 ≤ q`, `8 d² ≤ r ≤ q`,
--   `T = r (q - 1) - 1` and `U = q (r - 1) + d (q - 1)`,
--
--     `r * H_I(U) ≤ r * H_I(T) + 4 d² * (Δ q^k) * (r + k - 1).choose k`.
--
--   The blueprint hypothesis `k ≤ d` is automatic (`quotDim_le`) and is therefore not assumed.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Gap.lean#L65-L85
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Gap.lean#L65-L85

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.hilbert_gap (H : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I.IsPrime) (hd : 2 ≤ d) (hk : 1 ≤ quotDim I) {q r : ℕ} (hq : 2 ≤ q)
    (hr : 8 * d ^ 2 ≤ r) (hrq : r ≤ q) :
    r * hilbert I (q * (r - 1) + d * (q - 1)) ≤
      r * hilbert I (r * (q - 1) - 1) +
        4 * d ^ 2 * (degree I * q ^ quotDim I) * (r + quotDim I - 1).choose (quotDim I) := by sorry
