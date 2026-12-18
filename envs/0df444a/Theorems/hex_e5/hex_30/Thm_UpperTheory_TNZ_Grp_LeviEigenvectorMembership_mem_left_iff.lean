-- Prove2me | Theorems.hex_e5.hex_30.Thm_UpperTheory_TNZ_Grp_LeviEigenvectorMembership_mem_left_iff
-- name    : UpperTheory.TNZ.Grp.LeviEigenvectorMembership.mem_left_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:24:28.482159+00:00
-- url     : https://prove2.me/theorems/e530a16e-fde6-5e82-b989-1772a8d40760
-- title:
--   Levi Eigenvector Membership: mem left iff
-- statement:
--   The Levi Eigenvector Membership construction uses the mem left iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/LeviEigenvectorMembership.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/LeviEigenvectorMembership.lean#L14-L18

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_2c.hex_98.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_LeviEigenvectorMembership
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.LeviEigenvectorMembership
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.LeviEigenvectorMembership.mem_left_iff (hmul : ∀ g ∈ G.JSet, ∀ h ∈ G.JSet, g * h ∈ G.JSet) (hinv : ∀ g ∈ G.JSet, g⁻¹ ∈ G.JSet)
    {g : GL (Fin n) k} (hg : g ∈ G.JSet) (h : GL (Fin n) k) : g * h ∈ G.JSet ↔ h ∈ G.JSet := by sorry
