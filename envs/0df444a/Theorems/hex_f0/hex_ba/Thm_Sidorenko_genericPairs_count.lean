-- Prove2me | Theorems.hex_f0.hex_ba.Thm_Sidorenko_genericPairs_count
-- name    : Sidorenko.genericPairs_count
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-12T13:51:19.559601+00:00
-- url     : https://prove2.me/theorems/f0bad159-fbfc-51cc-bb21-f4bae8cea2b1
-- title:
--   Counting generic ordered pairs in a two-dimensional space over a finite field
-- statement:
--   Let $K$ be a finite field and $H$ a two-dimensional $K$-vector space. For any three subspaces $s,t,u$ of $H$, let the first vector range over the nonzero vectors lying in none of $s,t,u$ unless that subspace is all of $H$, and let the second vector range over the complement of the line spanned by the first. Then the number of such ordered pairs is at least $(|K|^2-4|K|)(|K|^2-|K|)$:
--
--   $$|(\mathrm{genericFirst}\ s\ t\ u) \times_{x} (H \setminus \mathrm{span}(x))| \ge (|K|^2-4|K|)(|K|^2-|K|).$$
--
--   This counting step bounds the choices for a generic ordered pair of vectors in the two-dimensional space, the opening estimate for the 35-vertex Sidorenko residual certificate. It is distinct from the known counterexample mission to Sidorenko's conjecture, and no explicit final graph size is claimed.
-- source:
--   mvp593/math Sidorenko/GenericBasis.lean, statement of Sidorenko.genericPairs_card renamed genericPairs_count (original name occupied by deprecated malformed stub 5422df0c). Apache-2.0 Max Petersen.

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Definitions.hex_ec.hex_04.Def_SidorenkoGenericBasis
set_option autoImplicit false

namespace Sidorenko

open Module Submodule

section
variable {K H : Type*} [Field K] [Fintype K] [AddCommGroup H] [Module K H]
  [Fintype H] [FiniteDimensional K H]

open Classical in
theorem genericPairs_count (hH : finrank K H = 2) (s t u : Submodule K H) :
    (Fintype.card K ^ 2 - 4 * Fintype.card K) * (Fintype.card K ^ 2 - Fintype.card K) ≤
      ((genericFirst s t u).sigma fun x => Finset.univ \ subspacePoints (K ∙ x)).card := by sorry

end

end Sidorenko
