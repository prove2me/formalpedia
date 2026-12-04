-- Prove2me | Theorems.hex_fa.hex_2e.Thm_OTPPerfectSecrecy_ciphertext_probability_uniform
-- name    : OTPPerfectSecrecy.ciphertext_probability_uniform
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T19:42:11.765287+00:00
-- url     : https://prove2.me/theorems/fa2e2083-fa89-5881-885a-ee4deb22aeef
-- title:
--   Every ciphertext has the same marginal probability
-- statement:
--   For every bit length, message PMF, and ciphertext, the marginal ciphertext probability is the reciprocal of the number of keys.
-- source:
--   formalverification/lean4crypto, commit 46fc1fa8403c240958a5f7e607ee707aadc986fd, OTP/PerfectSecrecy.lean, lines 306–326; dependencies: https://github.com/formalverification/lean4crypto/tree/46fc1fa8403c240958a5f7e607ee707aadc986fd/OTP

import Mathlib
import Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel

namespace OTPPerfectSecrecy
theorem ciphertext_probability_uniform {n : Nat} (μM : PMF (Plaintext n)) (c : Ciphertext n) :
    (μC μM) c = (Fintype.card (Key n) : ENNReal)⁻¹ := by sorry
end OTPPerfectSecrecy
