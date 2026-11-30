-- Prove2me | Theorems.hex_f2.hex_0f.Thm_P2M_GlobalTheory_Proof_exists_semisimplification__partial_step_204b8730740f
-- name    : P2M_GlobalTheory_Proof_exists_semisimplification__partial_step_204b8730740f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:20:57.763853+00:00
-- url     : https://prove2.me/theorems/f20f88da-ba3c-4ce9-a2ce-ec33e3c4c987
-- title:
--   P2 M Global Theory Proof exists semisimplification  partial step 204b8730740f: P2 M Global Theory Proof exists semisimplification  partial step 204b8730740f
-- statement:
--   The P2 M Global Theory Proof exists semisimplification  partial step 204b8730740f construction uses the P2 M Global Theory Proof exists semisimplification  partial step 204b8730740f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsSemisimplificationOf.lean#L61-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsSemisimplificationOf.lean#L61-L249

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.exists_semisimplification'
variable {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V] [Module k V]

theorem P2M_GlobalTheory_Proof_exists_semisimplification__partial_step_204b8730740f (ρ : Representation k Γ V) (U U' : Submodule k V) (hU : Stable ρ U)
    (hU' : Stable ρ U') (hle : U' ≤ U)
    (hmax : ∀ X, Stable ρ X → U' ≤ X → X ≤ U → X = U' ∨ X = U) (h : Partial ρ U') : Partial ρ U := by sorry

alias «GlobalTheory».«Proof».«exists_semisimplification'».«partial_step» := P2M_GlobalTheory_Proof_exists_semisimplification__partial_step_204b8730740f
