-- Prove2me | Theorems.hex_f6.hex_a1.Thm_GlobalTheory_TraceJacobian_exists_ringHom_eval
-- name    : GlobalTheory.TraceJacobian.exists_ringHom_eval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:11:59.417858+00:00
-- url     : https://prove2.me/theorems/f6a11deb-1421-5817-80f2-7eccd0ab642f
-- title:
--   Trace Jacobian: exists ring Hom eval
-- statement:
--   The Trace Jacobian construction uses the exists ring Hom eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantDvdTraceOfJacobianFiniteColength.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantDvdTraceOfJacobianFiniteColength.lean#L47-L52

import Mathlib
import Definitions.hex_cf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitDetOfProductMapNeZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTraceEqFormMulDiagonal
import Definitions.hex_57.hex_54.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantDvdTraceOfJacobianFiniteColength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceJacobian

theorem GlobalTheory.TraceJacobian.exists_ringHom_eval {A B σ : Type} [CommRing A] [CommRing B] [Finite σ] (ι : A →+* B)
    (K : Ideal B) [h : IsAdicComplete K B] (a : σ → B) (ha : ∀ j, a j ∈ K) :
    ∃ θ : MvPowerSeries σ A →+* B, (∀ c, θ (C c) = ι c) ∧ ∀ j, θ (X j) = a j := by sorry
