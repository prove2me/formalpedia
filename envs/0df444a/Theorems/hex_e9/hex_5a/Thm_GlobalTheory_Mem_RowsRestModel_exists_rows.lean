-- Prove2me | Theorems.hex_e9.hex_5a.Thm_GlobalTheory_Mem_RowsRestModel_exists_rows
-- name    : GlobalTheory.Mem.RowsRestModel.exists_rows
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:50:44.692078+00:00
-- url     : https://prove2.me/theorems/e95aad35-55bb-5b2b-b78d-dc618d76daba
-- title:
--   Rows Rest Model: exists rows
-- statement:
--   The Rows Rest Model construction uses the exists rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ModelLamPDef.lean#L309-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ModelLamPDef.lean#L309-L319

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsRestModel
open Formalism.BasicNotions NumberField
variable {B : Base}

theorem GlobalTheory.Mem.RowsRestModel.exists_rows (C₀ : Cols B) (n n₀ a : ℕ) : ∃ (C : Cols B) (W : RowsRest B C),
    W.what₂.Drows = n ∧ W.what₂.D0 = n₀ ∧ (∀ μ j, Module.finrank ℂ (W.what₂.Mt μ j) = a) ∧
      (∀ μ, Module.finrank ℂ (W.what₂.Amb μ) = 1) ∧ (∀ u, Nontrivial (W.what₂.Mu u)) ∧ W.what₂.muStar ≠ W.what₂.mu0 := by sorry
