-- Prove2me | Theorems.hex_eb.hex_3c.Thm_QuantumLTF_Membership_Supplement_qht_amplified_state_distance
-- name    : QuantumLTF.Membership.Supplement.qht_amplified_state_distance
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T10:33:40.640483+00:00
-- url     : https://prove2.me/theorems/eb3c5846-c35f-51e5-92bf-b2c691f7d4ff
-- title:
--   Signed overlap implies a robust normalized preparation bound
-- statement:
--   An approximately proportional vector can be normalized using the reverse triangle inequality. This changes its distance to the intended unit vector by at most twice the original error divided by the positive proportionality factor. The real part of the amplified overlap controls the squared distance between the unit output and the normalized good branch.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
open scoped InnerProductSpace
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.qht_amplified_state_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v w a : E) (hv : ‖v‖ = 1) (ha : ‖a‖ = 1)
    {b ε μ : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (hε' : ε < b)
    (hμ : 0 ≤ μ) (hw : ‖w-(b:ℂ) • v‖ ≤ ε)
    (hoverlap : 1-μ ≤ (⟪a, ((‖w‖:ℂ)⁻¹) • w⟫_ℂ).re) :
    ‖a-v‖ ≤ Real.sqrt (2*μ) + 2*ε/b := by sorry
