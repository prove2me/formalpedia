-- Prove2me | Theorems.hex_f7.hex_8c.Thm_GlobalTheory_HCAlphaGL_continuous_toUnits_Kinf
-- name    : GlobalTheory.HCAlphaGL.continuous_toUnits_Kinf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:40:39.808414+00:00
-- url     : https://prove2.me/theorems/f78c50d3-bfdc-578b-8df1-4668c3617dcc
-- title:
--   HCAlpha GL: continuous to Units Kinf
-- statement:
--   The HCAlpha GL construction uses the continuous to Units Kinf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraExistsReproducingTestFunctionGL.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraExistsReproducingTestFunctionGL.lean#L14-L15

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroMemSphSpace
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarishChandraReproducingFunctionGLinfinityStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraExistsReproducingTestFunctionGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCAlphaGL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCAlphaGL.continuous_toUnits_Kinf : Continuous (Unitary.toUnits : Kinf E a → GL (Fin a) (Cinf E)) := by sorry
