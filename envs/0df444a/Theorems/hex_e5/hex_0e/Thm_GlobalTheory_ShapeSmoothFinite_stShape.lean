-- Prove2me | Theorems.hex_e5.hex_0e.Thm_GlobalTheory_ShapeSmoothFinite_stShape
-- name    : GlobalTheory.ShapeSmoothFinite.stShape
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:27:04.754232+00:00
-- url     : https://prove2.me/theorems/e50efbe1-81dd-511d-b9fe-43a6d6a9b8fd
-- title:
--   Shape Smooth Finite: st Shape
-- statement:
--   The Shape Smooth Finite construction uses the st Shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoCoeffShapeSmoothCompactSupport.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoCoeffShapeSmoothCompactSupport.lean#L26-L29

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_cb.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffMulPolyMemCcMat
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastSide
import Definitions.hex_c9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiFiniteSubspace
import Definitions.hex_fb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoeffShapeSmoothCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Orb GlobalTheory.PsCo.Pc1
open Formalism.REAL (UJ KG toM)
open GlobalTheory GlobalTheory.ShapeSmoothFinite

theorem GlobalTheory.ShapeSmoothFinite.stShape : GlobalTheory.PsCo.Pc1.StShape := by sorry
