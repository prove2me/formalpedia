-- Prove2me | Theorems.hex_dc.hex_35.Thm_GlobalTheory_Mem_ImaginaryQuadraticNorm_isTotallyComplex_K
-- name    : GlobalTheory.Mem.ImaginaryQuadraticNorm.isTotallyComplex_K
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:57:51.789114+00:00
-- url     : https://prove2.me/theorems/dc354cc2-6e79-5ce1-be73-d190f6184648
-- title:
--   Imaginary Quadratic Norm: is Totally Complex K
-- statement:
--   The Imaginary Quadratic Norm construction uses the is Totally Complex K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormNonnegOfImagQuadratic.lean#L116-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormNonnegOfImagQuadratic.lean#L116-L127

import Mathlib
import Definitions.hex_f2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyRayDataOfNeZero
import Definitions.hex_98.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfinitelyManyPrimesInRayClassStatement
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNonnegOfImagQuadratic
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

theorem GlobalTheory.Mem.ImaginaryQuadraticNorm.isTotallyComplex_K (H : Host R) : IsTotallyComplex H.K := by sorry
