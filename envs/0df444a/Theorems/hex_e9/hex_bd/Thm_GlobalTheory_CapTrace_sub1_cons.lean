-- Prove2me | Theorems.hex_e9.hex_bd.Thm_GlobalTheory_CapTrace_sub1_cons
-- name    : GlobalTheory.CapTrace.sub1_cons
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:05:03.859412+00:00
-- url     : https://prove2.me/theorems/e9bdab49-c4a4-584c-b7e7-3eeaccb65eac
-- title:
--   Cap Trace: sub1 cons
-- statement:
--   The Cap Trace construction uses the sub1 cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemOfQdetMem.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemOfQdetMem.lean#L21-L21

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfQdetMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CapTrace
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CapTrace.sub1_cons (p : ℂ × A) (L : List (ℂ × A)) : sub1 (p :: L) = dprod L • p.2 + p.1 • sub1 L := by sorry
