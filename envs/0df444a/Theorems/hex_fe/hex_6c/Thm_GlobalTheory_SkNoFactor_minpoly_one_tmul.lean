-- Prove2me | Theorems.hex_fe.hex_6c.Thm_GlobalTheory_SkNoFactor_minpoly_one_tmul
-- name    : GlobalTheory.SkNoFactor.minpoly_one_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:13.632466+00:00
-- url     : https://prove2.me/theorems/fe6c830d-25a9-5b2e-8692-c2e3195c52b8
-- title:
--   Sk No Factor: minpoly one tmul
-- statement:
--   The Sk No Factor construction uses the minpoly one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinpolyEqOfAevalOfLinearIndependent.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinpolyEqOfAevalOfLinearIndependent.lean#L31-L44

import Mathlib
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMemOfSpanBaseChange
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_c2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRatAlgebraDecompFactorwiseStatement
import Definitions.hex_11.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyEqOfAevalOfLinearIndependent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Polynomial
open GlobalTheory GlobalTheory.SkNoFactor

theorem GlobalTheory.SkNoFactor.minpoly_one_tmul {F B : Type} [Field F] [Ring B] [Algebra F B] [FiniteDimensional F B]
    (K : Type) [Field K] [Algebra F K] (y : B) :
    minpoly K ((1 : K) ⊗ₜ[F] y) = (minpoly F y).map (algebraMap F K) := by sorry
