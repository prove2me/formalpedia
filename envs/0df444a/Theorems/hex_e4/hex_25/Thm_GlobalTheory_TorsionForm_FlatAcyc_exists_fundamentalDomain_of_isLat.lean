-- Prove2me | Theorems.hex_e4.hex_25.Thm_GlobalTheory_TorsionForm_FlatAcyc_exists_fundamentalDomain_of_isLat
-- name    : GlobalTheory.TorsionForm.FlatAcyc.exists_fundamentalDomain_of_isLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:36:00.28472+00:00
-- url     : https://prove2.me/theorems/e425265e-5212-4b68-8172-7bc9bf337d69
-- title:
--   Flat Acyc: exists fundamental Domain of is Lat
-- statement:
--   The Flat Acyc construction uses the exists fundamental Domain of is Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFundamentalDomainOfIsLat.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFundamentalDomainOfIsLat.lean#L8-L20

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainOfIsLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc

theorem GlobalTheory.TorsionForm.FlatAcyc.exists_fundamentalDomain_of_isLat : ∀ {g : ℕ} (M : Submodule ℤ (Fl g)), IsLat M →
    ∃ D : Set (Fl g), MeasurableSet D ∧ Bornology.IsBounded D ∧
      IsAddFundamentalDomain M.toAddSubgroup D volume := by sorry
