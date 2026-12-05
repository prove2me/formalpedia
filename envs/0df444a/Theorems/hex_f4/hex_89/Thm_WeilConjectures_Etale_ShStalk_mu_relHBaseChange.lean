-- Prove2me | Theorems.hex_f4.hex_89.Thm_WeilConjectures_Etale_ShStalk_mu_relHBaseChange
-- name    : WeilConjectures.Etale.ShStalk.mu_relHBaseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:41.980683+00:00
-- url     : https://prove2.me/theorems/f489a23c-deef-598f-a649-4d6c28ab1fb1
-- title:
--   The base change of relative cohomology is compatible with the strict henselization comparison
-- statement:
--   Let $Y'=Y\times_XX'$ be a cartesian square with $f:Y\to X$, $g:X'\to X$, $f':Y'\to X'$, $g':Y'\to Y$, $f$ and $f'$ quasi-compact and quasi-separated, and $s'$ a geometric point of $X'$ with separably closed field (universe $u$). For a neighbourhood $j$ of $gs'$, a neighbourhood $k$ of $s'$ with a map $b$ to the base change of $j$, and $x\in\operatorname{Ext}^q(\mathbb Z[V_j\times_XY],G)$: the comparison to $H^q(Y'\times_{X'}\operatorname{Spec}\mathcal O^{sh}_{s'},\cdot)$ of the base-changed class equals `PhiBC` applied to the comparison of $x$ to $H^q(Y\times_X\operatorname{Spec}\mathcal O^{sh}_{gs'},\cdot)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_86.hex_ad.Def_WeilConjectures_Etale_StalkBaseChangeSec

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ShStalk
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe w u
open ProLim CohPb
variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

theorem WeilConjectures.Etale.ShStalk.mu_relHBaseChange (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (j : I₀ (s' ≫ g)) (k : I₀ s')
    (b : (J₀ s').obj k ⟶ (bcN g s').obj ((J₀ (s' ≫ g)).obj j))
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y)
      ((smallEtaleBaseChange f).obj ((D₀ (s' ≫ g)).obj j))) G q) :
    ProLim.mu (c := cY s' f') (psh s' f') (hpY s' f') q ((smallEtalePullback g').obj G) k
        ((Ext.mk₀ ((freeSheafFunctor _).map (bfp f' s' b))).comp
          (relHBaseChange h q G _ x) (zero_add q)) =
      PhiBC h s' q G
        (ProLim.mu (c := cY (s' ≫ g) f) (psh (s' ≫ g) f) (hpY (s' ≫ g) f) q G j x) := by sorry
