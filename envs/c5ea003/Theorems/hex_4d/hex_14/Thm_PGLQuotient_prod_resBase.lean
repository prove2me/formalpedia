-- Prove2me | Theorems.hex_4d.hex_14.Thm_PGLQuotient_prod_resBase
-- name    : PGLQuotient.prod_resBase
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T10:46:32.572229+00:00
-- url     : https://prove2.me/theorems/4d1458e3-cd52-493d-ae44-152bba162250
-- title:
--   The residual product equals `q^{-R(g)}` once the zeroth coordinate has been switched off.
-- statement:
--   The residual product equals `q^{-R(g)}` once the zeroth coordinate has been switched off.
--
--   ```lean
--   theorem PGLQuotient.prod_resBase(hq : 1 < q) (g : Vertex d) (h0 : 0 < d - 1) :
--       ∏ k, resBase q d k ^ (Function.update g ⟨0, h0⟩ 0 k) = (q ^ resExp g)⁻¹ := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Algebra/PGLQuotient/CuspTail.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Algebra/PGLQuotient/CuspTail.lean#L71

-- Thm stub generated from Algebra/PGLQuotient/CuspTail.lean
import Mathlib
import Definitions.hex_e5.hex_26.Def_Algebra_PGLQuotient_CuspTail
import Definitions.hex_d1.hex_74.Def_Algebra_PGLQuotient_HeightThreshold
import Definitions.hex_94.hex_94.Def_Algebra_PGLQuotient_VertexModel

/-!
# The sharp cusp-tail estimate of order `T^{-d}`

For the standard arithmetic quotient of the Bruhat–Tits building of `PGL_d(F_q((t^{-1})))`,
with the normalised lattice-minima height `α` of `Algebra.PGLQuotient.VertexModel`, we prove
the two-sided cusp-tail estimate

`c · T^{-d} ≤ mass {α > T} ≤ C · T^{-d}`   for all `T ≥ 1`.

The upper bound is the delicate half: the naive estimate coming from the integrability
threshold only gives `T^{-r}` for every `r < d`.  The sharp exponent is obtained by
*fibering the gap lattice over the height exponent*: the linear form
`N(g) = ∑_k (d-1-k) g_k = d log_q α` determines the first gap coordinate `g_0` once the
remaining coordinates are known, and the residual exponent `R(g) = ∑_k k(d-1-k) g_k` does not
involve `g_0` at all.  Hence `∑_{N(g) = n} q^{-R(g)}` is bounded uniformly in `n`, and
summing the resulting geometric series in `n` produces the exact exponent `T^{-d}`.

The lower bound comes from a single vertex on the cusp ray `λ = (n, 0, …, 0)`.
-/

open PGLQuotient

open Finset

variable {d : ℕ} {q : ℝ}



/-! ### The fibering majorant -/

theorem PGLQuotient.prod_resBase(hq : 1 < q) (g : Vertex d) (h0 : 0 < d - 1) :
    ∏ k, resBase q d k ^ (Function.update g ⟨0, h0⟩ 0 k) = (q ^ resExp g)⁻¹ := by sorry
