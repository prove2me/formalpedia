-- Prove2me | Theorems.hex_fa.hex_f3.Thm_JwsAlgKey_alg_confusion_example
-- name    : JwsAlgKey.alg_confusion_example
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:38:01.087668+00:00
-- url     : https://prove2.me/theorems/faf31176-eb7d-5bd9-b0fd-3d47189ec39d
-- title:
--   The RS256 to HS256 confusion of RFC 8725 section 2.1 is rejected even when the forged MAC verifies
-- statement:
--   Take the configuration with supported list `RS256`, `HS256` and one key record, identifier $1$ bound to `RS256`, and the check that holds for every algorithm and record. Then the configuration is well-formed, the token naming `RS256` and $1$ is accepted, and the token naming `HS256` and $1$ is not accepted. This is the instance of RFC 8725 section 2.1: the forged HMAC tag verifies (the check holds) but the key is not bound to HS256. Source: RFC 8725 sections 2.1 and 3.1.
-- source:
--   RFC 8725 section 2.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-2.1) and section 3.1

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

/-- The attack of RFC 8725 section 2.1.  A key store with one record, identifier 1 bound to "RS256",
supports "RS256" and "HS256".  Even if the check succeeds for every algorithm and record (the
forged HMAC tag verifies), the token naming "RS256" is accepted and the token naming "HS256" and
the same identifier is rejected; the key store is well-formed. -/
theorem alg_confusion_example :
    KeysWF (⟨["RS256", "HS256"], [⟨1, "RS256"⟩]⟩ : Config String ℕ) ∧
    accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩]⟩ : Config String ℕ) (fun _ _ => True) "RS256" 1 ∧
    ¬ accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩]⟩ : Config String ℕ) (fun _ _ => True) "HS256" 1 := by sorry

end JwsAlgKey
