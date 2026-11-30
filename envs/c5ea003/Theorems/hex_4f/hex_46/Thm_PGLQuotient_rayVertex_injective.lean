-- Prove2me | Theorems.hex_4f.hex_46.Thm_PGLQuotient_rayVertex_injective
-- name    : PGLQuotient.rayVertex_injective
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T10:48:07.938893+00:00
-- url     : https://prove2.me/theorems/4f460069-aed4-4f1c-8f95-d1c29374ccbb
-- title:
--   RayVertex injective
-- statement:
--   Formal statement of `PGLQuotient.rayVertex_injective` from the Aether Catalog (Algebra). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem PGLQuotient.rayVertex_injective(hd : 2 ≤ d) : Function.Injective (rayVertex d) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Algebra/PGLQuotient/HeightThreshold.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Algebra/PGLQuotient/HeightThreshold.lean#L180

-- Thm stub generated from Algebra/PGLQuotient/HeightThreshold.lean
import Mathlib
import Definitions.hex_d1.hex_74.Def_Algebra_PGLQuotient_HeightThreshold
import Definitions.hex_94.hex_94.Def_Algebra_PGLQuotient_VertexModel

/-!
# Integrability threshold for the lattice-minima height

Let `α` be the homothety-invariant normalised lattice-minima height on the standard
arithmetic quotient of the Bruhat–Tits building of `PGL_d(F_q((t^{-1})))`, modelled as in
`Algebra.PGLQuotient.VertexModel`.

The main theorem of this file is the *exact integrability threshold*

`Summable (fun g => vertexWeight q g * α g ^ s) ↔ s < d`,

i.e. `α ∈ L^r` precisely for `r < d` (in particular for `0 < r < d`).  The positive direction
is proved by factoring the majorant into a product of `d-1` independent geometric series over
the gap coordinates; the negative direction uses the cusp ray `λ = (n,0,…,0)`, along which the
mass decays exactly like `α^{-d}`.
-/

open PGLQuotient

open Finset





variable {d : ℕ} {q : ℝ}

theorem PGLQuotient.rayVertex_injective(hd : 2 ≤ d) : Function.Injective (rayVertex d) := by sorry
