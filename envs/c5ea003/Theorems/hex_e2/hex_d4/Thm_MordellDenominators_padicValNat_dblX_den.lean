-- Prove2me | Theorems.hex_e2.hex_d4.Thm_MordellDenominators_padicValNat_dblX_den
-- name    : MordellDenominators.padicValNat_dblX_den
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T02:56:53.71816+00:00
-- url     : https://prove2.me/theorems/e2d4e581-6318-4f4c-b9c7-bdc0a7784f8a
-- title:
--   Auxiliary computation of the valuation of the denominator produced by the
-- statement:
--   Auxiliary computation of the valuation of the denominator produced by the
--   duplication formula.
--
--   ```lean
--   theorem MordellDenominators.padicValNat_dblX_den{N : ℤ} {x y : ℚ} (h : OnCurve N x y) {l : ℕ}
--       (hl : l.Prime) (hd : l ∣ x.den) :
--       padicValNat l (dblX N x).den
--         = padicValNat l 4 + padicValNat l x.den := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/MordellDenominators/Valuation.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/MordellDenominators/Valuation.lean#L82

-- Thm stub generated from Cryptography/MordellDenominators/Valuation.lean
import Mathlib
import Definitions.hex_fa.hex_16.Def_Cryptography_MordellDenominators_Basic

/-!
# Exact `ℓ`-adic behaviour of denominators under duplication

`Basic.lean` shows that a prime in a denominator never disappears.  Here we
compute the exact multiplicity, which turns out to be rigid:

* for an **odd** prime `ℓ` in the denominator, duplication *preserves* the
  `ℓ`-adic valuation:
  `padicValNat ℓ (dblX N x).den = padicValNat ℓ x.den`
  (`MordellDenominators.padicValNat_den_dblX_odd`);
* for `ℓ = 2` the valuation increases by exactly `2`
  (`MordellDenominators.padicValNat_den_dblX_two`);
* a good prime `ℓ` *not yet* present enters with the exact valuation
  `2 v_ℓ(num y)` (`MordellDenominators.padicValNat_den_dblX_good`), so it
  enters iff it divides the numerator of the `y`-coordinate
  (`MordellDenominators.good_prime_dvd_den_dblX_iff`).

This is the elementary shadow of the formal-group statement `z(2P) = 2z + …`:
away from the residue characteristic of the multiplier, multiplication by `2`
is an isomorphism of the kernel of reduction, whereas at `ℓ = 2` it strictly
deepens it.  In particular a good prime, once present, occurs with the *same*
exponent forever — the denominators keep broadcasting it.
-/

open MordellDenominators

theorem MordellDenominators.padicValNat_dblX_den{N : ℤ} {x y : ℚ} (h : OnCurve N x y) {l : ℕ}
    (hl : l.Prime) (hd : l ∣ x.den) :
    padicValNat l (dblX N x).den
      = padicValNat l 4 + padicValNat l x.den := by sorry
