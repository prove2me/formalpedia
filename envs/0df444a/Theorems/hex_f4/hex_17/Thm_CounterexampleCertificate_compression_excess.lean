-- Prove2me | Theorems.hex_f4.hex_17.Thm_CounterexampleCertificate_compression_excess
-- name    : CounterexampleCertificate.compression_excess
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:51:45.641412+00:00
-- url     : https://prove2.me/theorems/f4177db9-186f-51c3-9dfd-d2476dbc1d2a
-- title:
--   Counterexample Certificate: compression excess
-- statement:
--   The compression certificate strictly exceeds the claimed edge bound.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Certificate.lean#L60-L69
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Certificate.lean#L60-L69

module
public import Mathlib
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
set_option autoImplicit true
@[expose] public section
public section
open CounterexampleCertificate

theorem CounterexampleCertificate.compression_excess (s : ℝ) (hs : 3 ≤ s) :
    (4 / 3 : ℝ) * (3 * s ^ 2 + 7) <
      4 * s ^ 2 + ((114 * s - 6) / (37 * s - 1)) ^ 2 +
        6 / (37 * s - 1) := by sorry
