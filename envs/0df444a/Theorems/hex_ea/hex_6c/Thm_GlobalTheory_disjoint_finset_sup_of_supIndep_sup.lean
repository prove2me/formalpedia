-- Prove2me | Theorems.hex_ea.hex_6c.Thm_GlobalTheory_disjoint_finset_sup_of_supIndep_sup
-- name    : GlobalTheory.disjoint_finset_sup_of_supIndep_sup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:20:20.783196+00:00
-- url     : https://prove2.me/theorems/ea6caae1-5e5a-48b7-8b4d-fe79ac2ea6b9
-- title:
--   Global Theory: disjoint finset sup of sup Indep sup
-- statement:
--   The Global Theory construction uses the disjoint finset sup of sup Indep sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DisjointFinsetSupOfSupIndepSup.lean#L5-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DisjointFinsetSupOfSupIndepSup.lean#L5-L37

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DisjointFinsetSupOfSupIndepSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.disjoint_finset_sup_of_supIndep_sup :
    ∀ (R V ι : Type) [Ring R] [AddCommGroup V] [Module R V] (F : Finset ι) (G B : ι → Submodule R V),
      F.SupIndep (fun i => G i ⊔ B i) → (∀ i ∈ F, Disjoint (G i) (B i)) →
        Disjoint (F.sup G) (F.sup B) := by sorry
