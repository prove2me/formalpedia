-- Prove2me | Theorems.hex_e0.hex_e8.Thm_WeilConjectures_TraceFormula_Additivity_isZero_pullback_pushforward_shriek
-- name    : WeilConjectures.TraceFormula.Additivity.isZero_pullback_pushforward_shriek
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:29.541026+00:00
-- url     : https://prove2.me/theorems/e0e8fe87-b5fc-5a6b-9cb7-611efc319eff
-- title:
--   Pulling back an extension by zero along a map missing its support gives zero
-- statement:
--   Let $\sigma:Y'\to X'$, $i:Z\to X'$ a closed immersion, $j:W\to Z$ an open immersion and $H$ an abelian étale sheaf on $W$. If $W\times_{X'}Y'$ (via $i\circ j$ and $\sigma$) is empty, then $\sigma^{*}\,i_*\,j_!\,H=0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Additivity.isZero_pullback_pushforward_shriek {X' Y' Z W : Scheme.{0}} (σ : Y' ⟶ X') (i : Z ⟶ X')
    [IsClosedImmersion i] (j : W ⟶ Z) [IsOpenImmersion j] (H : SmallEtaleAbelianSheaf W)
    (hE : IsEmpty ↑(pullback (j ≫ i) σ)) :
    IsZero ((smallEtalePullback σ).obj ((smallEtalePushforward i).obj ((shriek j).obj H))) := by sorry
