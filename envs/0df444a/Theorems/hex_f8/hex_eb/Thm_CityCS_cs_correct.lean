-- Prove2me | Theorems.hex_f8.hex_eb.Thm_CityCS_cs_correct
-- name    : CityCS.cs_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T20:30:29.971192+00:00
-- url     : https://prove2.me/theorems/f8eb5383-d52e-5523-9952-3cb177039d72
-- title:
--   Cramer–Shoup is correct
-- statement:
--   For every finite commutative group $G$, element $g$, keyed hash $H$, key-generation coins, message $m$ and encryption coins: decrypting the encryption of $m$ returns $m$.
-- source:
--   Cramer, Shoup, A Practical Public Key Cryptosystem Provably Secure against Adaptive Chosen Ciphertext Attack, CRYPTO 1998, https://eprint.iacr.org/1998/006

import Mathlib
import Definitions.hex_a2.hex_e4.Def_CityCS

namespace CityCS

/-- **Correctness of Cramer–Shoup.** For every finite commutative group `G`, generator
candidate `g`, keyed hash `H`, key-generation coins `κ`, message `m` and encryption coins
`r`, decrypting an honest encryption returns `m`. -/
theorem cs_correct {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) (HK : Type)
    [Fintype HK] (H : HK → G × G × G → Zq G) (κ : (CS g HK H).KC) (m : G) (r : Zq G) :
    (CS g HK H).dec ((CS g HK H).keygen κ).2 ((CS g HK H).enc ((CS g HK H).keygen κ).1 m r) =
      some m := by sorry

end CityCS
