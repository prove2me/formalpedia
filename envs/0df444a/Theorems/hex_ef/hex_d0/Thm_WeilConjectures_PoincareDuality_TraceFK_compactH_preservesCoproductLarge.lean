-- Prove2me | Theorems.hex_ef.hex_d0.Thm_WeilConjectures_PoincareDuality_TraceFK_compactH_preservesCoproductLarge
-- name    : WeilConjectures.PoincareDuality.TraceFK.compactH_preservesCoproductLarge
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:22.190117+00:00
-- url     : https://prove2.me/theorems/efd0b94a-297d-5a66-be16-61ff92e3241a
-- title:
--   Compactly supported cohomology preserves coproducts
-- statement:
--   For $P$ quasi-compact and quasi-separated, $H^q_c(U,-)$ preserves coproducts of sheaves on $U$ indexed by large types.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open CategoryTheory.Limits.CoproductsFromFiniteFiltered
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.compactH_preservesCoproductLarge {U P : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] [CompactSpace P] [QuasiSeparatedSpace P] (q : ℕ)
    {I : Type 1} (G : I → SmallEtaleAbelianSheaf U) [HasCoproduct G] :
    PreservesColimit (Discrete.functor G) (compactH j q) := by sorry
