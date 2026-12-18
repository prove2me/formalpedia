-- Prove2me | Theorems.hex_e7.hex_76.Thm_JwsEmsaPss_verify_encode_jws
-- name    : JwsEmsaPss.verify_encode_jws
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:28:34.33484+00:00
-- url     : https://prove2.me/theorems/e7766e3b-ad2b-557e-9043-474a4d9c8dd4
-- title:
--   EMSA-PSS-VERIFY accepts EMSA-PSS-ENCODE at the JWS PS* parameters
-- statement:
--   **EMSA-PSS for JWS PS256, PS384 and PS512.** Take $s=h\in\{32,48,64\}$ (SHA-256, SHA-384, SHA-512 digest widths), MGF1 over the same hash, $\mathrm{emBits}=\mathrm{modBits}-1$ with $\mathrm{modBits}\ge 2048$, a message within the hash input limit and a salt of $h$ octets, as in RFC 7518 section 3.5. If the MGF1 length bound $\mathrm{emLen}-h-1\le 2^{32}h$ holds (it always does at these sizes), encoding succeeds with an $\mathrm{EM}$ of $\mathrm{emLen}$ octets whose leftmost bits are zeroed, and EMSA-PSS-VERIFY accepts it. This is the JWS instance of the general statement, with MGF1 defined from the hash rather than abstract.
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.1, sections 8.1, 9.1.1, 9.1.2, B.2.1; RFC 7518 section 3.5

import Mathlib
import Definitions.hex_aa.hex_68.Def_JwsEmsaPss

namespace JwsEmsaPss

/-- JWS PS256/PS384/PS512 (RFC 7518 §3.5): `sLen = hLen`, MGF1 with the same hash,
`emBits = modBits - 1` for a modulus of at least 2048 bits: EMSA-PSS-VERIFY accepts EMSA-PSS-ENCODE. -/
theorem verify_encode_jws (Hash : Octets → Octets) (hLen inputLimit modBits : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hh : hLen = 32 ∨ hLen = 48 ∨ hLen = 64)
    (hmod : 2048 ≤ modBits)
    (hbig : emLen (modBits - 1) - hLen - 1 ≤ 2 ^ 32 * hLen)
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = hLen) :
    ∃ em, encode Hash (mgf1Total Hash hLen) hLen hLen inputLimit M salt (modBits - 1) = .ok em ∧
      em.length = emLen (modBits - 1) ∧
      headLeftBitsZero (zeroBits (modBits - 1)) em = true ∧
      verify Hash (mgf1Total Hash hLen) hLen hLen inputLimit M em (modBits - 1) = true := by sorry

end JwsEmsaPss
