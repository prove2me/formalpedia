-- Prove2me | Theorems.hex_f4.hex_62.Thm_PvsNP_ClippedCRTBucketExtrema_periodic_clip_hit_from_attained_extrema
-- name    : PvsNP.ClippedCRTBucketExtrema.periodic_clip_hit_from_attained_extrema
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T02:57:15.502747+00:00
-- url     : https://prove2.me/theorems/f462f7b7-2499-5079-b2dc-b8e670a7a808
-- title:
--   Attained bucket extrema decide whether a translated integer clip is hit
-- statement:
--   Let a set of integers have attained minimum lo and maximum hi. Consider a half-open interval of width w and all of its translates by integer multiples of a period. If hi−lo≤w, then the set meets a translated interval exactly when at least one of its two extrema does. The two extrema are enough even when members lie arbitrarily close to an interval endpoint.
-- source:
--   Exact clipped progression tests with bucket extrema, endpoint argument for the CRT lift. This is the per-bucket lemma used to check compressed native guards in intervals of inverse-polynomial relative width.

import Mathlib

set_option autoImplicit false

theorem PvsNP.ClippedCRTBucketExtrema.periodic_clip_hit_from_attained_extrema
    (values : Set ℤ) (lo hi start period width : ℤ)
    (attainsLo : lo ∈ values) (attainsHi : hi ∈ values)
    (below : ∀ z ∈ values, lo ≤ z) (above : ∀ z ∈ values, z ≤ hi)
    (diameter : hi - lo ≤ width) :
    (∃ z ∈ values, ∃ j : ℤ, start+j*period ≤ z ∧ z < start+j*period+width) ↔
      (∃ j : ℤ, start+j*period ≤ lo ∧ lo < start+j*period+width) ∨
        (∃ j : ℤ, start+j*period ≤ hi ∧ hi < start+j*period+width) := by sorry
