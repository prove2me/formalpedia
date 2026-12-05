-- Prove2me | Theorems.hex_e5.hex_ad.Thm_WeilConjectures_Etale_exists_stage_constHom_of_limit
-- name    : WeilConjectures.Etale.exists_stage_constHom_of_limit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:24.872287+00:00
-- url     : https://prove2.me/theorems/e5ada56d-4cff-5257-9e73-8ad90d5762e3
-- title:
--   A map from a finite constant sheaf on a limit descends to a stage
-- statement:
--   Let $Y$ be a scheme, $(E_i)_{i\in I}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated terms, $X=\lim_iE_i$ with $p:X\to Y$, $A$ a finitely generated abelian group and $G$ an abelian sheaf on $Y_{\mathrm{et}}$. Every morphism $\beta:A_X\to p^*G$ from the constant sheaf comes from some stage: there are $j$ and $\beta_j:A_{E_j}\to G|_{E_j}$ such that $\beta$ is the pullback of $\beta_j$ along $X\to E_j$, up to the canonical identifications of pullbacks.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ), cohomology of a limit of qcqs schemes with affine transition maps, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ProLim

theorem WeilConjectures.Etale.exists_stage_constHom_of_limit {Y : Scheme.{0}} {I : Type} [SmallCategory I]
    [IsCofiltered I] {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
    (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
    [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
    (A : Ab.{1}) [Module.Finite ℤ A] (G : SmallEtaleAbelianSheaf Y)
    (β : const c.pt A ⟶ (smallEtalePullback p).obj G) :
    ∃ (j : I) (βj : const (E.obj j).left A ⟶ (smallEtalePullback (E.obj j).hom).obj G),
      β ≫ eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj G) (hp j).symm) =
        ((constIso (c.π.app j) A).inv ≫ (smallEtalePullback (c.π.app j)).map βj) ≫
        (smallEtalePullbackComp (c.π.app j) (E.obj j).hom).inv.app G := by sorry
