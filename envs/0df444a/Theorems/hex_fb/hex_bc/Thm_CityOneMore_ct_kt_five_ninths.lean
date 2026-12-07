-- Prove2me | Theorems.hex_fb.hex_bc.Thm_CityOneMore_ct_kt_five_ninths
-- name    : CityOneMore.ct_kt_five_ninths
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:19.612818+00:00
-- url     : https://prove2.me/theorems/fbbcfc6e-4a06-5a4d-86eb-5d45576bfc29
-- title:
--   The chosen-target to known-target reduction loses at most a factor $9/5$
-- statement:
--   In the setting of `ct_kt_equiv` with a prime exponent $e\ge3$: for all $n,m$ and every chosen-target adversary $A$,
--   $$\mathrm{Adv}^{\mathrm{ct}}_{n,m}(A)\le\tfrac95\,\mathrm{Adv}^{\mathrm{kt}}_m(\mathrm{ctktRed}(A)).$$
-- source:
--   M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, The One-More-RSA-Inversion Problems and the Security of Chaum's Blind Signature Scheme, J. Cryptology 16(3), 2003, https://eprint.iacr.org/2001/002 (constant in the equivalence theorem). Theorem number not verified against the paper

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

namespace CityOneMore

/-- **BNPS equivalence theorem with constant `9/5`.** For a prime exponent `e ≥ 3` the fixed
reduction `ctktRed` loses at most the factor `9/5`:
`Adv^{ct}_{n,m}(A) ≤ (9/5) · Adv^{kt}_m(ctktRed e n m A)`. -/
theorem ct_kt_five_ninths {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (gap : Bool) (φ : G ≃* G) (e : ℕ) [Fact e.Prime] [NeZero e] (he : 3 ≤ e)
    (hφ : ∀ x, φ.symm x = x ^ e) (n m : ℕ) (A : CTAdv G n m) :
    advCT gap φ n m A ≤ 9 / 5 * advKT gap φ m (ctktRed e n m A) := by
  sorry
end CityOneMore
