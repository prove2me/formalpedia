-- Prove2me | Theorems.hex_df.hex_22.Thm_JwsEddsaRom_sign_correspondence
-- name    : JwsEddsaRom.sign_correspondence
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T08:31:19.909582+00:00
-- url     : https://prove2.me/theorems/df22408a-25ac-5d38-b9d2-7124fb8f13b5
-- title:
--   The Schnorr signing response equals the RFC 8032 signature for a fixed challenge
-- statement:
--   **The Schnorr signing response of the game is the RFC 8032 signature.** Let $A$ be an additive abelian group, $B\in A$, $L\ne0$, and $x,r,e\in\mathbb Z/L$. The pair $\big([r]B,\ (r+e\,x).\mathrm{val}\big)$, i.e. the commitment $R=[r]B$ and the response $r+ex$ produced by the signing oracle of the Schnorr game for secret key $x$, nonce $r$ and challenge $e$, equals the signature $(\mathrm{enc}\,R,\,S)$ computed by `JwsEddsa.sign` for the identity codec, the secret scalar $x.\mathrm{val}$, the nonce scalar $r.\mathrm{val}$ and the hash function that always returns $e.\mathrm{val}$, namely $S=(r.\mathrm{val}+e.\mathrm{val}\cdot x.\mathrm{val})\bmod L$ (RFC 8032 section 3.3).
--
--   **Limits.** The hash is the constant $e.\mathrm{val}$, so this only identifies the response formula once the challenge is fixed; it says nothing about how the challenge is derived or about the deterministic nonce of RFC 8032 section 5.2.6.
-- source:
--   RFC 8032 section 3.3, https://www.rfc-editor.org/rfc/rfc8032.html: S = (r + k*s) mod L, R = [r]B; Schnorr response r + e*x: published definition CryptologyCity_SchnorrROM, id 4efe456f-28d7-5667-904a-5b7c9494f104.

import Definitions.hex_76.hex_03.Def_JwsEddsaRom

namespace JwsEddsaRom

theorem sign_correspondence {A : Type} [AddCommGroup A] (B : A) (L : ℕ) [NeZero L]
    (x r e : ZMod L) :
    (Multiplicative.toAdd ((Multiplicative.ofAdd B) ^ r.val), (r + e * x).val) =
      JwsEddsa.sign codec B L x.val r.val (fun _ _ => e.val) := by sorry

end JwsEddsaRom
