-- Prove2me | Theorems.hex_e6.hex_56.Thm_GlobalTheory_Chamber_rtStep_vec_mem
-- name    : GlobalTheory.Chamber.rtStep_vec_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:57:52.031935+00:00
-- url     : https://prove2.me/theorems/e656a7be-c16c-40be-a440-87e9f7878ec7
-- title:
--   Chamber: rt Step vec mem
-- statement:
--   The Chamber construction uses the rt Step vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RootDecomposeOrthogonal.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RootDecomposeOrthogonal.lean#L9-L10

import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_eb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootDecomposeOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber
variable {k : ℕ}

theorem GlobalTheory.Chamber.rtStep_vec_mem {P : Finset (SV k)} {w : SV k} (h : w ∈ P) : vec w ∈ aP P := by sorry
