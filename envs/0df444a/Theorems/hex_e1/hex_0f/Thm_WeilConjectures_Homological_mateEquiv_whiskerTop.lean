-- Prove2me | Theorems.hex_e1.hex_0f.Thm_WeilConjectures_Homological_mateEquiv_whiskerTop
-- name    : WeilConjectures.Homological.mateEquiv_whiskerTop
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:34.267355+00:00
-- url     : https://prove2.me/theorems/e10f083d-796a-5d55-8ed9-7dbd2bab2293
-- title:
--   Mates commute with whiskering on the top
-- statement:
--   For adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$, a two-square $\beta$ and $\alpha:G\to G'$, the mate of $\beta$ whiskered on the top by $\alpha$ is the mate of $\beta$ whiskered on the right by $\alpha$.
--   A *two-square* (`TwoSquare T L R B`) is a natural transformation $T\circ R\to L\circ B$; `hComp` pastes two-squares horizontally, and `whiskerTop`/`whiskerBottom` precompose or postcompose with natural transformations.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); E. Cheng, N. Gurski, E. Riehl, Multivariable adjunctions and mates, arXiv:1208.4520v2, Theorem 1.2 (Kelly–Street: taking mates is an isomorphism of double categories), p. 7. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory
variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G G' : C ⥤ E} {H H' : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

theorem WeilConjectures.Homological.mateEquiv_whiskerTop (β : TwoSquare G' L₁ L₂ H) (α : G ⟶ G') :
    mateEquiv adj₁ adj₂ (β.whiskerTop α) = (mateEquiv adj₁ adj₂ β).whiskerRight α := by sorry
