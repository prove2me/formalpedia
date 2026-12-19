-- Prove2me | Theorems.hex_f9.hex_f6.Thm_UpperTheory_ExcSet_sum_exponent_log_le
-- name    : UpperTheory.ExcSet.sum_exponent_log_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T07:12:09.944753+00:00
-- url     : https://prove2.me/theorems/f9f6b0ff-b929-55d1-82b6-f2901add8e7c
-- title:
--   Exc Set: sum exponent log le
-- statement:
--   The Exc Set construction uses the sum exponent log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExcSet.lean#L50-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExcSet.lean#L50-L73

import Mathlib
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_f8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExponentLogLeOfCut
import Definitions.hex_06.hex_17.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExcSet
import Theorems.hex_2f.hex_bb.Thm_Formalism_CohomologicalDescent_Down_hL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
open UpperTheory UpperTheory.ExcSet

theorem UpperTheory.ExcSet.sum_exponent_log_le (hC : Formalism.CohomologicalDescent.E.ExCut) (D : D7) (P : Par) (X' A : ℝ) (hH : P.Hyp) (hL : P.Large)
    (hR : LargeParameterEstimates.Rows P X' A) (hB : LargeParameterEstimates.Big P.L P.x X' A) (ι : Type) [Fintype ι] [DecidableEq ι] (W : Wts ι) (hW : W.Ok P)
    (hcard : Fintype.card ι = P.f) (hf : P.f = D.R.f) (hSp : W.Sp = Formalism.MainNotions.JumpSetsAlt.excSet D)
    (T : ℕ) (hT : W.T2.card ≤ T) (Q : Finset ℕ) (hQ : ∀ l ∈ Q, l.Prime) :
    ∑ l ∈ Q, (W.Jrec7 P l : ℝ) * Real.log (l : ℝ) ≤
      30 * (T : ℝ) * (P.m : ℝ) * P.b * P.L ^ 2 + 2 * (P.m : ℝ) * P.b := by sorry
