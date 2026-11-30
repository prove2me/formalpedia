-- Prove2me | Theorems.hex_fa.hex_65.Thm_GlobalTheory_PrimInv_intS_hsum
-- name    : GlobalTheory.PrimInv.intS_hsum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:04.723347+00:00
-- url     : https://prove2.me/theorems/fa659a02-6521-48bb-8d12-6942ee04c4b3
-- title:
--   Prim Inv: int S hsum
-- statement:
--   The Prim Inv construction uses the int S hsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveHahnSeriesInvertibleModPrimePow.lean#L62-L67

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
variable {A : ValuationSubring Ω}

theorem GlobalTheory.PrimInv.intS_hsum {X : HahnSeries ℚ Ω} (hX : 0 < X.orderTop) (h : IntS A X) :
    IntS A (HahnSeries.SummableFamily.powers X).hsum := by sorry
