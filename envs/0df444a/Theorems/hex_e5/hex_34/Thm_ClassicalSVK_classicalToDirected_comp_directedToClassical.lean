-- Prove2me | Theorems.hex_e5.hex_34.Thm_ClassicalSVK_classicalToDirected_comp_directedToClassical
-- name    : ClassicalSVK.classicalToDirected_comp_directedToClassical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:55:50.533859+00:00
-- url     : https://prove2.me/theorems/e53433c1-b3b7-5614-9f24-fe6a6272dc67
-- title:
--   Classical SVK: classical To Directed comp directed To Classical
-- statement:
--   The Classical SVK construction uses the classical To Directed comp directed To Classical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Iso.lean#L25-L30
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/ClassicalSVK/Bridge/Iso.lean#L25-L30

import Definitions.hex_f8.hex_33.Def_ClassicalSVK_Bridge_Naturality2
import Definitions.hex_dc.hex_c0.Def_ClassicalSVK_Bridge_Iso
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped FundamentalCategory
universe u
open ClassicalSVK
variable {X : Type u} [TopologicalSpace X]
attribute [local instance] ClassicalSVK._p2m_local_instance_e26e69fcde_14
attribute [local instance] ClassicalSVK._p2m_local_instance_e26e69fcde_15
attribute [local instance] Path.Homotopic.setoid Dipath.Dihomotopic.setoid

theorem ClassicalSVK.classicalToDirected_comp_directedToClassical :
    classicalToDirected (X := X) ⋙ directedToClassical (X := X) = 𝟭 (FundamentalGroupoid X) := by sorry
