-- Prove2me | Theorems.hex_e6.hex_e6.Thm_GlobalTheory_GenFibLift_exists_finitePresentation_lift
-- name    : GlobalTheory.GenFibLift.exists_finitePresentation_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:46:46.291348+00:00
-- url     : https://prove2.me/theorems/e6e624c0-39e0-5838-a1e8-5c808309949b
-- title:
--   Gen Fib Lift: exists finite Presentation lift
-- statement:
--   The Gen Fib Lift construction uses the exists finite Presentation lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleLiftGenericFibreOfFactorization.lean#L49-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleLiftGenericFibreOfFactorization.lean#L49-L131

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_61.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLiftGenericFibreOfFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
open GlobalTheory GlobalTheory.GenFibLift
open GlobalTheory.LocAcyc

theorem GlobalTheory.GenFibLift.exists_finitePresentation_lift (T R O : Type) [CommRing T] [CommRing R] [CommRing O]
    [Algebra T R] [Algebra R O] [Algebra T O] [IsScalarTower T R O]
    (U : Type) [CommRing U] [Algebra.FiniteType ℤ U] (u : U →+* GenFib T O) :
    ∃ (Z : Type) (_ : CommRing Z) (_ : Algebra R Z) (_ : Algebra T Z) (_ : IsScalarTower T R Z)
      (_ : Algebra.FinitePresentation R Z) (g : Z →ₐ[R] O) (w : U →+* GenFib T Z),
      (genFibMap (g.restrictScalars T)).comp w = u := by sorry
