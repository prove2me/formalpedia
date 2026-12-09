-- Prove2me | Theorems.hex_e1.hex_b6.Thm_GlobalTheory_HCSmoothGL_isAddHaarMeasure_volume_Lie
-- name    : GlobalTheory.HCSmoothGL.isAddHaarMeasure_volume_Lie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:30:06.115576+00:00
-- url     : https://prove2.me/theorems/e1b6fede-4b81-5ae0-aaf2-cdac3ffca677
-- title:
--   HCSmooth GL: is Add Haar Measure volume Lie
-- statement:
--   The HCSmooth GL construction uses the is Add Haar Measure volume Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionReproducingFormsGl.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionReproducingFormsGl.lean#L17-L21

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraExistsReproducingTestFunctionGL
import Definitions.hex_12.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlphaSmoothingFinite
import Definitions.hex_84.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingLaplacianPolySolutiStatement
import Definitions.hex_7d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaplacianPolynomialKillsHarishChandraFinitStatement
import Definitions.hex_b4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingFormsGl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HCSmoothGL
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.HCSmoothGL.isAddHaarMeasure_volume_Lie : (volume : Measure (Lie E a)).IsAddHaarMeasure := by sorry
