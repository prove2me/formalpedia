-- Prove2me | Theorems.hex_ff.hex_c9.Thm_GlobalTheory_StrictHensUnion_indEtale_of_algEquiv
-- name    : GlobalTheory.StrictHensUnion.indEtale_of_algEquiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:11:48.963703+00:00
-- url     : https://prove2.me/theorems/ffc90709-4eba-4089-9934-c8381236cf41
-- title:
--   Strict Hens Union: ind Etale of alg Equiv
-- statement:
--   The Strict Hens Union construction uses the ind Etale of alg Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictHenselisationOfDirectedUnion.lean#L184-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictHenselisationOfDirectedUnion.lean#L184-L193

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

theorem GlobalTheory.StrictHensUnion.indEtale_of_algEquiv {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (h : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap R A)) : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap R B) := by sorry
