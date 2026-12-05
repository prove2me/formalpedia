-- Prove2me | Theorems.hex_e9.hex_8d.Thm_WeilConjectures_Etale_LambdaInj_killsTorsionClasses
-- name    : WeilConjectures.Etale.LambdaInj.killsTorsionClasses
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:12.595407+00:00
-- url     : https://prove2.me/theorems/e98d2305-6495-5cc8-837d-f2e820bb2410
-- title:
--   On a quasi-compact quasi-separated scheme, torsion classes are killed by torsion embeddings
-- statement:
--   Let $X$ be a quasi-compact quasi-separated scheme (universe $u$). For every torsion abelian sheaf $F$ on $X_{ét}$, every $q$ and every class $\xi\in H^{q+1}(X_{ét},F)$, there is a monomorphism $F\to F'$ into a torsion sheaf $F'$ killing $\xi$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {X : Scheme.{u}}
variable (F : SmallEtaleAbelianSheaf X)
variable {F}

theorem WeilConjectures.Etale.LambdaInj.killsTorsionClasses (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] :
    GabberAffine.KillsTorsionClasses X := by sorry
