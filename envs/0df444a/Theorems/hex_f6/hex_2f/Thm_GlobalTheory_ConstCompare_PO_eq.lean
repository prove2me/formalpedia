-- Prove2me | Theorems.hex_f6.hex_2f.Thm_GlobalTheory_ConstCompare_PO_eq
-- name    : GlobalTheory.ConstCompare.PO_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:24:31.958353+00:00
-- url     : https://prove2.me/theorems/f62fd771-27cf-5220-a260-5c2ada4742c2
-- title:
--   Const Compare: PO eq
-- statement:
--   The Const Compare construction uses the PO eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L60-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L60-L60

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}

theorem GlobalTheory.ConstCompare.PO_eq (L : SizeData₂ D) : WeightAlgebra.PO D L = DimensionConstantBounds.PO L := by sorry
