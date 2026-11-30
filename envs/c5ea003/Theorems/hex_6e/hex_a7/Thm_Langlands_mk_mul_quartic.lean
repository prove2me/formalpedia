-- Prove2me | Theorems.hex_6e.hex_a7.Thm_Langlands_mk_mul_quartic
-- name    : Langlands.mk_mul_quartic
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T15:45:26.529977+00:00
-- url     : https://prove2.me/theorems/6ea7be51-3293-4050-bdf0-0b0954dc4af5
-- title:
--   Rationality of a local L-series attached to a degree-four linear recursion:
-- statement:
--   Rationality of a local L-series attached to a degree-four linear recursion:
--   the GL(4) shape.
--
--   ```lean
--   theorem Langlands.mk_mul_quartic(u : ℕ → R) (c1 c2 c3 c4 : R)
--       (h : ∀ k, u (k + 4) = c1 * u (k + 3) - c2 * u (k + 2) + c3 * u (k + 1) - c4 * u k) :
--       PowerSeries.mk u * (1 - C c1 * X + C c2 * X ^ 2 - C c3 * X ^ 3 + C c4 * X ^ 4)
--         = C (u 0) * X ^ 0 + C (u 1 - c1 * u 0) * X ^ 1
--           + C (u 2 - c1 * u 1 + c2 * u 0) * X ^ 2
--           + C (u 3 - c1 * u 2 + c2 * u 1 - c3 * u 0) * X ^ 3 := by sorry
--
--
--   variable {R : Type*} [CommRing R]
--
--
--
--
--
--
--
--
--
--
--
--
--   variable {R : Type*} [CommRing R]
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/LanglandsFunctorialityCore.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/LanglandsFunctorialityCore.lean#L143

-- Thm stub generated from Shared/LanglandsFunctorialityCore.lean
import Mathlib
import Definitions.hex_0c.hex_24.Def_Shared_LanglandsFunctorialityCore

/-!
# Langlands functoriality, I: Satake parameters, Hecke eigenvalues and local L-factors

This file develops, over an arbitrary commutative ring, the algebraic skeleton of the
local theory that underlies the Langlands program for `GL(2)`:

* the **Satake parameters** `(a, b)` of an unramified local representation of `GL(2)`;
* the associated **Hecke eigenvalue sequence** `hecke a b k` (the coefficient of the local
  L-function at `p ^ k`), defined by the classical degree-two recursion
  `a_{p^{k+2}} = a_p * a_{p^{k+1}} - χ(p) * a_{p^k}`;
* the **local L-function** as a formal power series, and the fact that it is the inverse of
  the degree-two Euler factor `(1 - a X)(1 - b X)`;
* the **Clebsch–Gordan / Hecke multiplicativity** identity
  `h_{n+d} * h_n = ∑_{i ≤ n} (ab)^{n-i} h_{d + 2i}`,
  which is the Satake-parameter shadow of the decomposition
  `Sym^m ⊗ Sym^n = ⊕_j Sym^{m+n-2j} ⊗ det^j`, and hence the local engine of functoriality;
* the **Ramanujan bound** `‖h_k‖ ≤ k + 1` for tempered (unitary) Satake parameters.

The general power-series lemma `PowerSeriesRecursion.mk_mul_eulerFactor` records the exact
equivalence "linear recursion of Hecke eigenvalues ↔ rationality of the local L-series with
prescribed Euler factor"; it is the workhorse for the `GL(3)` and `GL(4)` transfers in
`LanglandsSymmetricPower.lean`.
-/

open Langlands

open Finset PowerSeries


variable {R : Type*} [CommRing R]

theorem Langlands.mk_mul_quartic(u : ℕ → R) (c1 c2 c3 c4 : R)
    (h : ∀ k, u (k + 4) = c1 * u (k + 3) - c2 * u (k + 2) + c3 * u (k + 1) - c4 * u k) :
    PowerSeries.mk u * (1 - C c1 * X + C c2 * X ^ 2 - C c3 * X ^ 3 + C c4 * X ^ 4)
      = C (u 0) * X ^ 0 + C (u 1 - c1 * u 0) * X ^ 1
        + C (u 2 - c1 * u 1 + c2 * u 0) * X ^ 2
        + C (u 3 - c1 * u 2 + c2 * u 1 - c3 * u 0) * X ^ 3 := by sorry
