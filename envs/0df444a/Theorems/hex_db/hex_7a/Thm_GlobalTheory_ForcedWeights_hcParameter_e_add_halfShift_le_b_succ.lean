-- Prove2me | Theorems.hex_db.hex_7a.Thm_GlobalTheory_ForcedWeights_hcParameter_e_add_halfShift_le_b_succ
-- name    : GlobalTheory.ForcedWeights.hcParameter_e_add_halfShift_le_b_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:04:45.044157+00:00
-- url     : https://prove2.me/theorems/db7aa47c-3190-5d48-a038-0a4da5cc9a6b
-- title:
--   Forced Weights: hc Parameter e add half Shift le b succ
-- statement:
--   The Forced Weights construction uses the hc Parameter e add half Shift le b succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HcParameterEAddHalfShiftLeBSucc.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HcParameterEAddHalfShiftLeBSucc.lean#L30-L40

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_9d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamGeoEqFormula
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ForcedWeights
variable {R : Ranks} (P : HCParam R)

theorem GlobalTheory.ForcedWeights.hcParameter_e_add_halfShift_le_b_succ (i d : ℕ) (h : i + d + 1 < R.m) :
    P.e ⟨i, by omega⟩ + ((R.t : ℚ) + 3) / 2 ≤ P.b ⟨i + d + 1, h⟩ := by sorry
