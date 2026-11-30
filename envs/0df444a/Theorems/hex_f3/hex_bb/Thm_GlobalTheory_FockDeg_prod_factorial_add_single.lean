-- Prove2me | Theorems.hex_f3.hex_bb.Thm_GlobalTheory_FockDeg_prod_factorial_add_single
-- name    : GlobalTheory.FockDeg.prod_factorial_add_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:35:48.527903+00:00
-- url     : https://prove2.me/theorems/f3bb254d-1f72-5197-b92c-f430c6e6389c
-- title:
--   Fock Deg: prod factorial add single
-- statement:
--   The Fock Deg construction uses the prod factorial add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L70-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L70-L87

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
variable {σ : Type}

theorem GlobalTheory.FockDeg.prod_factorial_add_single [DecidableEq σ] (i : σ) (α : σ →₀ ℕ) :
    (α + Finsupp.single i 1).prod (fun _ k => (k.factorial : ℂ)) =
      ((α i : ℂ) + 1) * α.prod (fun _ k => (k.factorial : ℂ)) := by sorry
