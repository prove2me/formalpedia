-- Prove2me | Theorems.hex_e7.hex_4d.Thm_GlobalTheory_Mem_ImaginaryQuadraticNorm_finrank_K
-- name    : GlobalTheory.Mem.ImaginaryQuadraticNorm.finrank_K
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:57:51.309395+00:00
-- url     : https://prove2.me/theorems/e74daa35-1426-541c-86c4-670c8f85cbc3
-- title:
--   Imaginary Quadratic Norm: finrank K
-- statement:
--   The Imaginary Quadratic Norm construction uses the finrank K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormNonnegOfImagQuadratic.lean#L113-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormNonnegOfImagQuadratic.lean#L113-L114

import Mathlib
import Definitions.hex_f2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyRayDataOfNeZero
import Definitions.hex_98.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfinitelyManyPrimesInRayClassStatement
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNonnegOfImagQuadratic
import Theorems.hex_75.hex_68.Thm_Formalism_FrobeniusOrbits_SplitK_finrank_K
import Theorems.hex_0c.hex_a4.Thm_Formalism_HC_HostRaw_finrank_K

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ImaginaryQuadraticNorm
variable {R : Ranks}

theorem GlobalTheory.Mem.ImaginaryQuadraticNorm.finrank_K (H : Host R) : Module.finrank ℚ H.K = 2 := by sorry
