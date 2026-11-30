-- Prove2me | Theorems.hex_dd.hex_ff.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_GS_mem_supp_iff
-- name    : Formalism.InvariantFactorPaths.GelfandTsetlinBases.GS.mem_supp_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T11:41:55.456059+00:00
-- url     : https://prove2.me/theorems/ddff9907-d0e3-4027-b8f3-b4f7210a87e4
-- title:
--   GS: mem supp iff
-- statement:
--   The GS construction uses the mem supp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/GenSpace.lean#L604-L614
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/GenSpace.lean#L604-L614

import Mathlib
import Definitions.hex_e2.hex_70.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_GenSpaceFacts
import Definitions.hex_d0.hex_98.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_ExistsSuppOfEvalNe
import Definitions.hex_1c.hex_eb.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_GenSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
open Formalism.InvariantFactorPaths.GelfandTsetlinBases.GS
variable {k : Type*} [Field k] {ι ζ : Type*} {n : ℕ} (isVec : ι → Bool) (S : Set ι) [DecidablePred (· ∈ S)]

theorem Formalism.InvariantFactorPaths.GelfandTsetlinBases.GS.mem_supp_iff (last : Bool) (m : Fin n) (hm : if last then m.val + 1 = n else m.val = 0)
    (G : MvPolynomial (LVar ι ζ n) k) (j : ℤ) :
    j ∈ (genAct k isVec S last G).coeff.support ↔ ∃ ν, IsWeightOf isVec S (genSpace isVec S G) ν ∧ ν m = j := by sorry
