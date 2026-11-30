-- Prove2me | Theorems.hex_50.hex_92.Thm_Cryptography_WeilBLS_WeilPairing_bilinear_right
-- name    : Cryptography.WeilBLS.WeilPairing.bilinear_right
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T02:46:37.683499+00:00
-- url     : https://prove2.me/theorems/5092d9ba-6fb2-4d9a-a3c0-3e4d2acf2992
-- title:
--   Weil-pairing bilinearity in the second argument.
-- statement:
--   Weil-pairing bilinearity in the second argument.
--
--   ```lean
--   theorem Cryptography.WeilBLS.WeilPairing.bilinear_right(b : ℕ) (P Q : torsionPoints W n) :
--       e.pair P (b • Q) = e.pair P Q ^ b := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/WeilPairingBLS.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/WeilPairingBLS.lean#L87

-- Thm stub generated from Cryptography/WeilPairingBLS.lean
import Mathlib
import Definitions.hex_37.hex_b9.Def_Cryptography_WeilPairingBLS
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Finset.Card

/-!
# Weil pairings and the algebraic security core of BLS signatures

This development uses Mathlib's nonsingular affine points of a `WeierstrassCurve`.
A `WeilPairing` is the standard algebraic interface on the `n`-torsion subgroup:
bilinearity, alternation, image torsion, and nondegeneracy.  The BLS result is the
algebraic EUF-CMA-to-CDH reduction under the explicit fresh-message random-oracle
programming event.  Aggregate correctness and constant group-element size are also proved.
-/

open scoped BigOperators
open Finset

open Cryptography.WeilBLS

universe u v

variable {F : Type u} [Field F] [DecidableEq F]




open WeilPairing

variable {W : WeierstrassCurve F} {n : ℕ} {μ : Type v} [CommGroup μ]
    (e : WeilPairing W n μ)

theorem Cryptography.WeilBLS.WeilPairing.bilinear_right(b : ℕ) (P Q : torsionPoints W n) :
    e.pair P (b • Q) = e.pair P Q ^ b := by sorry
