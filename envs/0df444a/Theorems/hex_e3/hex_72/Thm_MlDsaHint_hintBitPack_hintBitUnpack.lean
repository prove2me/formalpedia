-- Prove2me | Theorems.hex_e3.hex_72.Thm_MlDsaHint_hintBitPack_hintBitUnpack
-- name    : MlDsaHint.hintBitPack_hintBitUnpack
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T03:05:43.002783+00:00
-- url     : https://prove2.me/theorems/e372ec76-bc07-591e-94a2-170ba261af1f
-- title:
--   Every byte string accepted by HintBitUnpack is the canonical HintBitPack of its decoding
-- statement:
--   **Strictness of the hint decoder.** Let $\omega<256$, let $y$ be a byte string of length $\omega+k$ and suppose HintBitUnpack (Algorithm 21) accepts $y$, returning a list $\mathbf h$. Then $\mathbf h$ has $k$ sets, at most $\omega$ elements in total, and HintBitPack (Algorithm 20) applied to $\mathbf h$ is exactly $y$. In other words, every byte string the decoder accepts is the canonical encoding of the hint it decodes to: the decoder's rejection tests (counts below Index or above $\omega$, positions not strictly increasing within a polynomial, non-zero unused position bytes) leave no room for a second encoding. Limits: only the hint part of a signature; it does not cover the rest of `sigDecode`.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Section 7.1, Algorithms 20 and 21; Section 7.2 (sigEncode, Algorithms 26 and 27)

import Mathlib
import Definitions.hex_ab.hex_57.Def_MlDsaHint

namespace MlDsaHint

/-- Strictness of `HintBitUnpack` (FIPS 204 Algorithm 21): whenever a byte string `y` of length `ω + k` is
accepted and decodes to a hint `h`, the hint has `k` polynomials and at most `ω` ones, and re-encoding `h`
gives back exactly `y`. -/
theorem hintBitPack_hintBitUnpack (ω k : ℕ) (hω : ω < 256) (y : List (Fin 256))
    (hy : y.length = ω + k) (h : List (Finset (Fin 256))) (hu : hintBitUnpack ω k y = some h) :
    h.length = k ∧ (h.map Finset.card).sum ≤ ω ∧ hintBitPack ω h = y := by sorry

end MlDsaHint
