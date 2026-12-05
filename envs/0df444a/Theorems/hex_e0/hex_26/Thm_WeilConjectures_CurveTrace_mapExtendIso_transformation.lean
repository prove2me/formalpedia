-- Prove2me | Theorems.hex_e0.hex_26.Thm_WeilConjectures_CurveTrace_mapExtendIso_transformation
-- name    : WeilConjectures.CurveTrace.mapExtendIso_transformation
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:32:53.134127+00:00
-- url     : https://prove2.me/theorems/e026de64-f93e-5354-b809-c678f0dea9cd
-- title:
--   Extension of complexes from $\mathbb N$ to $\mathbb Z$ is natural in the functor
-- statement:
--   Let $a:F\Rightarrow G$ be a natural transformation of additive functors between preadditive categories with zero objects and $K$ a cochain complex indexed by $\mathbb N$. The comparison isomorphisms `mapExtendIso` for $F$ and $G$ are compatible with $a$: applying $a$ to the extension of $K$ and then the comparison for $G$ equals the comparison for $F$ followed by the extension of $a_K$.
-- source:
--   Auxiliary lemma of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor

open WeilConjectures
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] {F G : C ⥤ D} [F.Additive] [G.Additive]
  (a : F ⟶ G) (K : CochainComplex C ℕ)

theorem WeilConjectures.CurveTrace.mapExtendIso_transformation :
    (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app
        (K.extend ComplexShape.embeddingUpNat) ≫ (mapExtendIso G K).hom =
      (mapExtendIso F K).hom ≫ extendMap
        ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℕ)).app K) ComplexShape.embeddingUpNat := by sorry
