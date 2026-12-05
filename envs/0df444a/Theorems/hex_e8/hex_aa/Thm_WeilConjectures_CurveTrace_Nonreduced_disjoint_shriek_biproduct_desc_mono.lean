-- Prove2me | Theorems.hex_e8.hex_aa.Thm_WeilConjectures_CurveTrace_Nonreduced_disjoint_shriek_biproduct_desc_mono
-- name    : WeilConjectures.CurveTrace.Nonreduced.disjoint_shriek_biproduct_desc_mono
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:19:58.158826+00:00
-- url     : https://prove2.me/theorems/e8aa8b2d-123d-53aa-9b6e-a28f5588aad6
-- title:
--   A sum of monomorphisms from extensions by zero with disjoint supports is a monomorphism
-- statement:
--   Let $u_i:V_i\to P$ ($i$ in a finite type) be open immersions with pairwise disjoint images, $F_i$ sheaves on $V_i$ and $a_i:u_{i!}F_i\to B$ monomorphisms. Then $\bigoplus_iu_{i!}F_i\to B$ induced by the $a_i$ is a monomorphism.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.4, p. 307; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.29.10 (tag 03PU), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.disjoint_shriek_biproduct_desc_mono
    {P : Scheme.{0}} {I : Type} [Fintype I] (V : I → Scheme.{0})
    (u : ∀ i, V i ⟶ P) [∀ i, IsOpenImmersion (u i)]
    (F : ∀ i, SmallEtaleAbelianSheaf (V i)) (B : SmallEtaleAbelianSheaf P)
    (a : ∀ i, (shriek (u i)).obj (F i) ⟶ B)
    (ha : ∀ i, Mono (a i))
    (hd : Pairwise (fun i j => Disjoint (Set.range (u i)) (Set.range (u j)))) :
    Mono (biproduct.desc a) := by sorry
