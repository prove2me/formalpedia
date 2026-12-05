-- Prove2me | Theorems.hex_fd.hex_a0.Thm_WeilConjectures_TraceFormula_Finiteness_finiteDimensional_algebraicClosure_of_essFiniteType
-- name    : WeilConjectures.TraceFormula.Finiteness.finiteDimensional_algebraicClosure_of_essFiniteType
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:44.238834+00:00
-- url     : https://prove2.me/theorems/fda0e221-a5ee-5f30-9364-86e2d7a7431a
-- title:
--   The algebraic closure of a field in an essentially finite type extension is finite
-- statement:
--   Let $E/F$ be a field extension that is essentially of finite type. Then the algebraic closure of $F$ in $E$ is finite-dimensional over $F$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped IntermediateField.algebraAdjoinAdjoin
variable (F E : Type*) [Field F] [Field E] [Algebra F E]

theorem WeilConjectures.TraceFormula.Finiteness.finiteDimensional_algebraicClosure_of_essFiniteType [Algebra.EssFiniteType F E] :
    FiniteDimensional F (algebraicClosure F E) := by sorry
