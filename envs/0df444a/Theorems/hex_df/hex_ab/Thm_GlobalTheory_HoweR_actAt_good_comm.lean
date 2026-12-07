-- Prove2me | Theorems.hex_df.hex_ab.Thm_GlobalTheory_HoweR_actAt_good_comm
-- name    : GlobalTheory.HoweR.actAt_good_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:07:57.472989+00:00
-- url     : https://prove2.me/theorems/dfabc52c-b708-5c80-9916-03423ed83df0
-- title:
--   Howe R: act At good comm
-- statement:
--   The Howe R construction uses the act At good comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean#L90-L97

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_48.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyBlockUnitaryOfISupIntertwinerRangeStatement
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.actAt_good_comm : ∀ (T : Type) [Fintype T] [DecidableEq T] (V : T → Type) [∀ w, AddCommGroup (V w)]
    [∀ w, Module ℂ (V w)], ∀ (R S : T → ℕ) (a : ∀ w, Mat (R w) (S w) →ₗ[ℂ] Module.End ℂ (V w)), (∀ w, Good (a w)) →
    (∀ w, Good (actAt w (a w))) ∧ ∀ w w', w ≠ w' → ∀ Z Z' v,
      actAt w (a w) Z (actAt w' (a w') Z' v) = actAt w' (a w') Z' (actAt w (a w) Z v) := by sorry
