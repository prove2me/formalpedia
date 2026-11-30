-- Prove2me | Theorems.hex_f3.hex_5d.Thm_PGLQuotient_autOrder_rank_two
-- name    : PGLQuotient.autOrder_rank_two
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T10:44:44.229387+00:00
-- url     : https://prove2.me/theorems/f35d8097-9eeb-4cce-98b3-c8fae117f2f6
-- title:
--   The exact order of the vertex stabiliser in rank two.
-- statement:
--   The exact order of the vertex stabiliser in rank two.
--
--   ```lean
--   theorem PGLQuotient.autOrder_rank_two(hq : 1 < q) (g : Vertex 2) :
--       autOrder q g = if g 0 = 0 then q * (q - 1) * (q ^ 2 - 1)
--         else (q - 1) ^ 2 * q ^ (g 0 + 1) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Algebra/PGLQuotient/HeightZetaRankTwo.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Algebra/PGLQuotient/HeightZetaRankTwo.lean#L53

-- Thm stub generated from Algebra/PGLQuotient/HeightZetaRankTwo.lean
import Mathlib
import Definitions.hex_e5.hex_26.Def_Algebra_PGLQuotient_CuspTail
import Definitions.hex_e9.hex_cb.Def_Algebra_PGLQuotient_HeightZetaRankTwo
import Definitions.hex_94.hex_94.Def_Algebra_PGLQuotient_VertexModel

/-!
# Rank two: exact vertex volume and the height zeta function

For `d = 2` the standard arithmetic quotient is the ray `Γ \ X` of Serre's theory of trees:
the vertex `λ = (n, 0)` has stabiliser of order `|GL_2(F_q)|` for `n = 0` and
`(q-1)^2 q^{n+1}` for `n ≥ 1`.  We compute here, with no sorries:

* `autOrder_rank_two` : the exact stabiliser order;
* `heightZeta_rank_two` : the positive-moment height zeta function
  `Z(s) = ∑_λ α(λ)^s / |Aut λ|` in closed form for `s < 2`, exhibiting it as a *rational*
  function of `u = q^{s/2}`, namely
  `Z = 1/(q(q-1)(q^2-1)) + u/((q-1)^2 q (q-u))`,
  whose unique pole sits at `u = q`, i.e. exactly at `s = d = 2`;
* `vertexMass_rank_two`, `vertexVolume_rank_two` : the closed product form of the vertex
  volume, obtained by specialising to `s = 0`:
  `∑_λ 1/|Aut λ| = 2/((q-1)^2 (q^2-1))`, so the `PGL`-normalised vertex volume is
  `(q-1) ∑_λ 1/|Aut λ| = 2/((q-1)(q^2-1))`;
* `heightZeta_rank_two_unbounded` : `Z(s) → ∞` as `s ↑ 2`, i.e. the pole is genuine.
-/

open PGLQuotient

open Finset

variable {q : ℝ}

/-! ### Explicit rank-two data -/

theorem PGLQuotient.autOrder_rank_two(hq : 1 < q) (g : Vertex 2) :
    autOrder q g = if g 0 = 0 then q * (q - 1) * (q ^ 2 - 1)
      else (q - 1) ^ 2 * q ^ (g 0 + 1) := by sorry
