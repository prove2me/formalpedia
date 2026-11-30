-- Prove2me | Theorems.hex_db.hex_b2.Thm_ClassicalSVK_classicalToDirected_naturality
-- name    : ClassicalSVK.classicalToDirected_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:55:26.128438+00:00
-- url     : https://prove2.me/theorems/dbb2678a-a279-5e73-83cf-cdfec3225a5b
-- title:
--   Classical SVK: classical To Directed naturality
-- statement:
--   The Classical SVK construction uses the classical To Directed naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Naturality2.lean#L18-L38
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Naturality2.lean#L18-L38

import Definitions.hex_00.hex_f3.Def_ClassicalSVK_Bridge_Naturality
import Definitions.hex_f8.hex_33.Def_ClassicalSVK_Bridge_Naturality2
set_option autoImplicit true
open CategoryTheory
open scoped unitInterval FundamentalCategory
universe u
open ClassicalSVK
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
attribute [local instance] ClassicalSVK._p2m_local_instance_24940d04b6_12
attribute [local instance] ClassicalSVK._p2m_local_instance_24940d04b6_13
attribute [local instance] ClassicalSVK._p2m_local_instance_24940d04b6_14
attribute [local instance] ClassicalSVK._p2m_local_instance_24940d04b6_15
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid

theorem ClassicalSVK.classicalToDirected_naturality (f : dTopCat.of X ⟶ dTopCat.of Y) :
    (CategoryTheory.Grpd.forgetToCat.map
        (FundamentalGroupoid.fundamentalGroupoidFunctor.map
          (TopCat.ofHom f.toContinuousMap))).toFunctor ⋙
      classicalToDirected (X := Y) =
      classicalToDirected (X := X) ⋙
        (FundamentalCategory.fundamentalCategoryFunctor.map f).toFunctor := by sorry
