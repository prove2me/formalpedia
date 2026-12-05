-- Prove2me | Theorems.hex_e4.hex_1c.Thm_GlobalTheory_IsomMulTorus_trace_inv
-- name    : GlobalTheory.IsomMulTorus.trace_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:48:31.606653+00:00
-- url     : https://prove2.me/theorems/e41c68a0-c195-59c8-a460-5a8cdb3261a8
-- title:
--   Isom Mul Torus: trace inv
-- statement:
--   The Isom Mul Torus construction uses the trace inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormLinearIsometryEqMulNormOneTorus.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormLinearIsometryEqMulNormOneTorus.lean#L15-L18

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMatInjective
import Definitions.hex_7e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormLinearIsometryEqMulNormOneTorus
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.IsomMulTorus
open GlobalTheory.UnitLemma

theorem GlobalTheory.IsomMulTorus.trace_inv {K : UQ} (B : InvAlg K) (w : B.A) :
    Algebra.trace K.E B.A (B.σ w) = K.c (Algebra.trace K.E B.A w) := by sorry
