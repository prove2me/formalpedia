-- Prove2me | Theorems.hex_e2.hex_8f.Thm_GlobalTheory_JSW_mspan_le_rspan
-- name    : GlobalTheory.JSW.mspan_le_rspan
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:56:15.488415+00:00
-- url     : https://prove2.me/theorems/e28f6811-5ba9-5eb7-bb4f-b0450bf8bf51
-- title:
--   JSW: mspan le rspan
-- statement:
--   The JSW construction uses the mspan le rspan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixSpanLeRapidSpan.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixSpanLeRapidSpan.lean#L12-L22

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_6b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzRapidDecayColumnStatement
import Definitions.hex_ea.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSmoothKernelRepresentationStatement
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSpanLeRapidSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory NumberField
open GlobalTheory GlobalTheory.JSW
open GlobalTheory.CuspRep

theorem GlobalTheory.JSW.mspan_le_rspan : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
    (π : GlobalTheory.CuspRep.CuspSub E a), GlobalTheory.JSW.mspan π ≤ GlobalTheory.JSW.rspan π := by sorry
