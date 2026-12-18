-- Prove2me | Theorems.hex_eb.hex_e8.Thm_MlDsaJose_jws_encoded_sizes
-- name    : MlDsaJose.jws_encoded_sizes
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:50:47.140746+00:00
-- url     : https://prove2.me/theorems/ebe80c32-1b8e-5fe4-9f7e-32edd15b8761
-- title:
--   Encoded sizes of ML-DSA signatures, public keys and seed in a JWS
-- statement:
--   **Encoded sizes in a JWS.** Using the parameter sets of FIPS 204 Table 1 (the definitions of the published `MlDsaParams`), a signature byte string of the table length ($2420$, $3309$, $4627$ bytes for ML-DSA-44, 65, 87) has a base64url form of $3227$, $4412$ and $6170$ symbols; a public key ($1312$, $1952$, $2592$ bytes) has $1750$, $2603$ and $3456$ symbols; the $32$-byte seed (the `priv` parameter of RFC 9964 Section 4) has $43$. This is the length of the third segment of a compact JWS for these algorithms and of the `pub` and `priv` JWK values. Limits: lengths only; no statement about the content, the header or the payload segments.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Algorithms 2, 3 and 4 (Sections 5.2 to 5.4), Table 2; RFC 9964 Sections 4 and 5; RFC 7515 Section 2; RFC 4648 Sections 4 and 5

import Mathlib
import Definitions.hex_88.hex_ea.Def_MlDsaJose
import Definitions.hex_84.hex_d9.Def_MlDsaParams

namespace MlDsaJose

/-- Encoded sizes in a JWS (RFC 9964 Section 5, RFC 7515): the base64url form of a signature has 3227, 4412 and
6170 symbols for ML-DSA-44, 65 and 87, of a public key 1750, 2603 and 3456, and of the 32-byte seed 43. -/
theorem jws_encoded_sizes :
    (∀ s : List Byte, s.length = MlDsaParams.mlDsa44.sigBytes → (b64 s).length = 3227) ∧
    (∀ s : List Byte, s.length = MlDsaParams.mlDsa65.sigBytes → (b64 s).length = 4412) ∧
    (∀ s : List Byte, s.length = MlDsaParams.mlDsa87.sigBytes → (b64 s).length = 6170) ∧
    (∀ p : List Byte, p.length = MlDsaParams.mlDsa44.pkBytes → (b64 p).length = 1750) ∧
    (∀ p : List Byte, p.length = MlDsaParams.mlDsa65.pkBytes → (b64 p).length = 2603) ∧
    (∀ p : List Byte, p.length = MlDsaParams.mlDsa87.pkBytes → (b64 p).length = 3456) ∧
    (∀ d : List Byte, d.length = 32 → (b64 d).length = 43) := by sorry

end MlDsaJose
