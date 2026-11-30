-- Prove2me | Theorems.hex_e0.hex_a0.Thm_GlobalTheory_StrictHensUnion_DivIdx_el_mem
-- name    : GlobalTheory.StrictHensUnion.DivIdx.el_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:11:13.992224+00:00
-- url     : https://prove2.me/theorems/e0a08fbc-f1df-5d05-8777-e360ce7e6297
-- title:
--   Div Idx: el mem
-- statement:
--   The Div Idx construction uses the el mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictHenselisationOfDirectedUnion.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictHenselisationOfDirectedUnion.lean#L45-L46

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.StrictHensUnion

theorem GlobalTheory.StrictHensUnion.DivIdx.el_mem {A : Type} [CommRing A] {M : Submonoid A} (x : DivIdx M) : x.el ∈ M := by sorry
