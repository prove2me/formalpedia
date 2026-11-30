-- Prove2me | Theorems.hex_fb.hex_7f.Thm_AlgebraicGeometry_Scheme_ProEt_faithful_sheafPullback
-- name    : AlgebraicGeometry.Scheme.ProEt.faithful_sheafPullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-26T12:41:02.827451+00:00
-- url     : https://prove2.me/theorems/fb7fd014-376b-4c92-9287-e6b983f1c3f0
-- title:
--   Lemma 5.1.2 (first assertion) — pullback from the étale to the pro-étale site is faithful
-- statement:
--   Let $X$ be a scheme. Its **pro-étale site** $X_{\text{proét}}$ is the category of weakly étale $X$-schemes with the pro-étale topology, and $X_{\text{ét}}$ is its small étale site. The inclusion $X_{\text{ét}} \to X_{\text{proét}}$ induces a pullback functor on sheaves
--
--   $$
--   \nu^* : \operatorname{Shv}(X_{\text{ét}}, A) \longrightarrow \operatorname{Shv}(X_{\text{proét}}, A),
--   $$
--
--   left adjoint to restriction $\nu_*$. The functor $\nu^*$ is **faithful**.
--
--   Together with fullness this says that étale sheaves embed into pro-étale sheaves without loss of information.
--
--   **Formalization Note** The paper treats sheaves of sets. The Lean statement is for sheaves with values in a category $A$ having the limits and colimits needed for sheafification, exact filtered colimits (`AB5OfSize`), weak sheafification on the pro-étale and affine pro-étale sites, and for which $\nu_*$ is a right adjoint.
-- source:
--   B. Bhatt, P. Scholze, The pro-étale topology for schemes, https://arxiv.org/abs/1309.1198 (v2, 17 Dec 2014), Lemma 5.1.2 (p. 34 of the arXiv v2 PDF), first assertion, faithfulness. Lean source: idealson-nexources/proetale (fork of chrisflav/proetale by C. Merten, J. Jiang and contributors, Apache-2.0), commit 2983805, file Proetale/Topology/Comparison/Affine.lean, lines 1699-1700 (`AlgebraicGeometry.Scheme.ProEt.faithful_sheafPullback`).

import Mathlib
import Definitions.hex_85.hex_b2.Def_ProEtale_Comparator_Definitions
import Definitions.hex_d7.hex_04.Def_ProEtale_Algebra_Etale
import Definitions.hex_20.hex_66.Def_ProEtale_Algebra_FaithfullyFlat
import Definitions.hex_21.hex_42.Def_ProEtale_Algebra_Ind
import Definitions.hex_e1.hex_39.Def_ProEtale_Algebra_IndEtale
import Definitions.hex_c9.hex_bc.Def_ProEtale_Algebra_IndWeaklyEtale
import Definitions.hex_f0.hex_6b.Def_ProEtale_Algebra_WeaklyEtale
import Definitions.hex_2a.hex_20.Def_ProEtale_Mathlib_Algebra_Category_AlgCat_FilteredColimits
import Definitions.hex_73.hex_35.Def_ProEtale_Mathlib_Algebra_Category_CommAlgCat_Limits
import Definitions.hex_f5.hex_8b.Def_ProEtale_Mathlib_Algebra_Homology_ShortComplex_Exact
import Definitions.hex_16.hex_4b.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_Ind
import Definitions.hex_ee.hex_9a.Def_ProEtale_Mathlib_CategoryTheory_MorphismProperty_OfObjectProperty
import Definitions.hex_c3.hex_f3.Def_ProEtale_Mathlib_RingTheory_Ideal_Pure
import Definitions.hex_84.hex_41.Def_ProEtale_Morphisms_ProAffineEtale
import Definitions.hex_d0.hex_64.Def_ProEtale_Morphisms_WeaklyEtale
import Definitions.hex_a3.hex_46.Def_ProEtale_Topology_Comparison_Affine

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option relaxedAutoImplicit false

universe w u
open CategoryTheory MorphismProperty Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
variable {S : Scheme.{u}}
variable (S : Scheme.{u})
variable (A : Type*) [Category A]
variable {A} [HasColimitsOfSize.{u, u + 1} A] [HasFilteredColimitsOfSize.{u, u} A]
  [AB5OfSize.{u, u} A]
open AlgebraicGeometry.Scheme.ProEt
variable [HasLimitsOfSize.{u, u + 1} A] [HasWeakSheafify (ProEt.topology S) A]
  [HasWeakSheafify (AffineProEt.topology S) A]
  [(ProEt.sheafPushforward S A).IsRightAdjoint]

theorem AlgebraicGeometry.Scheme.ProEt.faithful_sheafPullback : (sheafPullback S A).Faithful := by sorry
