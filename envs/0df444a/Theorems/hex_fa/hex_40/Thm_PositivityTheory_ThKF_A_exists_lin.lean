-- Prove2me | Theorems.hex_fa.hex_40.Thm_PositivityTheory_ThKF_A_exists_lin
-- name    : PositivityTheory.ThKF.A.exists_lin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:17:00.178897+00:00
-- url     : https://prove2.me/theorems/fa40b861-3fca-5861-a096-59f063bcd432
-- title:
--   A: exists lin
-- statement:
--   The A construction uses the exists lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsCharNe.lean#L158-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsCharNe.lean#L158-L170

import Mathlib
import Definitions.hex_cc.hex_ec.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_25.hex_b2.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_EqOfInner
import Definitions.hex_48.hex_c0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsCharNe
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_SecRingIso_exists_lin
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_ThetaAct_exists_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.A
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThKF.W GlobalTheory.HeisSchA
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF.A.exists_lin {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (S : Module.End ℂ ((κ → AF F) → ℂ))
    (hp : ∀ Φ ∈ schA F κ, S Φ ∈ schA F κ)
    (hS : ∀ m, ∀ Φ ∈ schA F κ, S (schr ψ (finE2 F m) Φ) = schr ψ (finE2 F m) (S Φ)) :
    ∃ T : SInf F κ →ₗ[ℂ] SInf F κ, ∀ f : SInf F κ, ∀ g ∈ SB (κ → Af F), S (pureA F f g) = pureA F (T f) g := by sorry
