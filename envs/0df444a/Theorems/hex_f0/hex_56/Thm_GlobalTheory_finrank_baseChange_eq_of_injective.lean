-- Prove2me | Theorems.hex_f0.hex_56.Thm_GlobalTheory_finrank_baseChange_eq_of_injective
-- name    : GlobalTheory.finrank_baseChange_eq_of_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:35:51.216482+00:00
-- url     : https://prove2.me/theorems/f0566d82-63e0-54ca-a865-6dd244854114
-- title:
--   Global Theory: finrank base Change eq of injective
-- statement:
--   The Global Theory construction uses the finrank base Change eq of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean#L173-L176

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open Semicont
variable {R : Type*} [CommRing R] {E F : Type*} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

theorem GlobalTheory.finrank_baseChange_eq_of_injective (P : Submodule R E) (k : Type*) [Field k] [Algebra R k]
    (h : Injective (P.subtype.lTensor k)) :
    finrank k (k ⊗[R] P) = finrank k (P.baseChange k) := by sorry
