-- Prove2me | Theorems.hex_e9.hex_5f.Thm_GlobalTheory_HCFGL_coreFiniteGL
-- name    : GlobalTheory.HCFGL.coreFiniteGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:36:03.982141+00:00
-- url     : https://prove2.me/theorems/e95f4ceb-2a65-565e-a0bc-789957d58b23
-- title:
--   HCFGL: core Finite GL
-- statement:
--   The HCFGL construction uses the core Finite GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFinitenessTotallyComplexGLProof.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFinitenessTotallyComplexGLProof.lean#L35-L50

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMemStatement
import Definitions.hex_af.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraUniformSmoothingTestFunctionStatement
import Definitions.hex_ba.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspFormsFixedLevelKtypesStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsSpanLevelStatement
import Definitions.hex_e8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessTotallyComplexGLProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory
open GlobalTheory GlobalTheory.HCFGL

theorem GlobalTheory.HCFGL.coreFiniteGL : CoreFiniteGL := by sorry
