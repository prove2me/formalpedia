-- Prove2me | Theorems.hex_fd.hex_b8.Thm_GlobalTheory_RelabDR_wholeL_bijective_sqs
-- name    : GlobalTheory.RelabDR.wholeL_bijective_sqs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:55:07.015757+00:00
-- url     : https://prove2.me/theorems/fdb81d4b-421b-5d9a-b67f-1172f21393d9
-- title:
--   Relab DR: whole L bijective sqs
-- statement:
--   The Relab DR construction uses the whole L bijective sqs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormRelabelling.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormRelabelling.lean#L11-L15

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_7c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormRelabelling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
open GlobalTheory GlobalTheory.RelabDR
variable {D : D7} (O : Setup D)

theorem GlobalTheory.RelabDR.wholeL_bijective_sqs : Function.Bijective (wholeL O) := by sorry
