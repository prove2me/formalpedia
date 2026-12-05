-- Prove2me | Theorems.hex_f9.hex_44.Thm_WeilConjectures_Etale_exists_stage_lift_of_finite
-- name    : WeilConjectures.Etale.exists_stage_lift_of_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:50.393877+00:00
-- url     : https://prove2.me/theorems/f944b3f8-b855-52f7-87fb-f47d56937d0c
-- title:
--   Classes in Ext on a limit come from a stage, for finitely generated sources
-- statement:
--   With $Y$, $(E_i)$, $X=\lim_iE_i$ and $p:X\to Y$ as above, let $G$ be an abelian sheaf on $Y_{\mathrm{et}}$, $q\in\mathbb N$ and $A$ a finitely generated abelian group. Every homomorphism $\varphi:A\to\operatorname{Ext}^q(\mathbb Z_X,p^*G)=H^q(X,p^*G)$ factors as $\mu_j\circ\psi$ through $\psi:A\to\operatorname{Ext}^q(\mathbb Z_{E_j},G)$ for some stage $j$, where $\mu_j$ is the comparison map from stage $j$ to the limit.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ), cohomology of a limit of qcqs schemes with affine transition maps, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry WeilConjectures.Etale WeilConjectures.Etale.ProLim
universe u

theorem WeilConjectures.Etale.exists_stage_lift_of_finite {Y : Scheme.{u}} {I : Type u} [SmallCategory I]
    [IsCofiltered I] {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
    (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
    [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
    (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})
    (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    (φ : A →+ Ext (freeSheaf (Scheme.smallEtaleTopology c.pt) (topEt c.pt)) ((pstar p).obj G) q) :
    ∃ (j : I) (ψ : A →+ Ext (freeSheaf (Scheme.smallEtaleTopology Y) (E.obj j)) G q),
      (WeilConjectures.Etale.ProLim.mu p hp q G j).comp ψ = φ := by sorry
