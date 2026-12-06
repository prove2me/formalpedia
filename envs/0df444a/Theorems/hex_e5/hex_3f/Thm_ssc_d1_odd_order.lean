-- Prove2me | Theorems.hex_e5.hex_3f.Thm_ssc_d1_odd_order
-- name    : ssc_d1_odd_order
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:24.22056+00:00
-- url     : https://prove2.me/theorems/e53fbc7a-f4db-5fad-953b-b9f4f523d4c3
-- title:
--   Exact signed odd-part search
-- statement:
--   The bounded search of powers of two returns an allowed valuation and the exact signed odd quotient whenever such a factorization exists.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, packed slot denominators. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_08.hex_f2.Def_SscExplicitRows

theorem ssc_d1_odd_order (i : ℕ) (h : ℤ) (existsOdd : ∃ u : ℕ, u ≤ i ∧ ∃ d : ℤ, Odd d ∧ h=2^u*d) :
    let v := Ssc.D1.oddOrder i h
    v ≤ i ∧ Odd (h/2^v) ∧ h=2^v*(h/2^v) := by sorry
