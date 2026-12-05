-- Prove2me | Theorems.hex_ef.hex_27.Thm_WeilConjectures_Etale_B7_killsRestrictedTorsionClasses_of_cover
-- name    : WeilConjectures.Etale.B7.killsRestrictedTorsionClasses_of_cover
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:44.9604+00:00
-- url     : https://prove2.me/theorems/ef279e8b-c7ea-50cf-b3f3-5f35af145b9d
-- title:
--   Killing restricted classes by finite covers over a noetherian ring
-- statement:
--   Let $A$ be a noetherian ring and $I\subseteq A$ an ideal. Assume that for every $n$, every finite $A$-algebra $B$ which is a domain and every finite abelian group $M$, `CoverKills B (IB) (n+1) M` holds. Then the restricted killing property holds for $\operatorname{Spec}A/I\to\operatorname{Spec}A$: every class of positive degree in $H^{q+1}(\operatorname{Spec}A/I,F|)$, for a torsion sheaf $F$ on $\operatorname{Spec}A$, is killed by some injection $F\to F'$ into a torsion sheaf.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.B7
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
open TorsionKilling
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem WeilConjectures.Etale.B7.killsRestrictedTorsionClasses_of_cover [IsNoetherianRing A]
    (hdom : ∀ (n : ℕ) (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
      (M : Ab.{u + 1}) [Finite (ToType M)], CoverKills B (I.map (algebraMap A B)) (n + 1) M) :
    GabberAffine.KillsRestrictedTorsionClasses (HenselPair.specMk I) := by sorry
