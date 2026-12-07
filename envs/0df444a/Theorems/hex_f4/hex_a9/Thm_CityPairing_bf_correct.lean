-- Prove2me | Theorems.hex_f4.hex_a9.Thm_CityPairing_bf_correct
-- name    : CityPairing.bf_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:26.026476+00:00
-- url     : https://prove2.me/theorems/f4a9b5ac-bc6d-523d-8a22-d4c03f26bbf8
-- title:
--   Correctness of Boneh–Franklin encryption
-- statement:
--   For all $s,r\in\mathbb Z/p$, $Q\in G$, $H_2\colon G_T\to W$ and $m\in W$: the ciphertext $(rP,\,m+H_2(r\cdot e(Q,sP)))$ for the public key $Q$ under $P_{pub}=sP$ decrypts to $m$ with the private key $sQ$.
-- source:
--   D. Boneh, M. Franklin, Identity-Based Encryption from the Weil Pairing, CRYPTO 2001 / SIAM J. Comput. 32(3), 2003, https://eprint.iacr.org/2001/090

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

namespace CityPairing

/-- **Correctness of Boneh–Franklin encryption (BF03 §4.1).** A ciphertext for the public
key `Q` (`= H₁(id)`) under `Ppub = s • P` decrypts to the message with the private key
`s • Q`. -/
theorem bf_correct {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    {W : Type} [AddCommGroup W] (B : BilinGroup p G GT) (H2 : GT → W) (s r : ZMod p) (Q : G)
    (m : W) :
    bfDec B H2 (s • Q) (bfEnc B (s • B.P) Q H2 m r) = m := by sorry

end CityPairing
