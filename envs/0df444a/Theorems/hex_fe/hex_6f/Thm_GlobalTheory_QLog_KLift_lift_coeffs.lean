-- Prove2me | Theorems.hex_fe.hex_6f.Thm_GlobalTheory_QLog_KLift_lift_coeffs
-- name    : GlobalTheory.QLog.KLift.lift_coeffs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:59:46.31649+00:00
-- url     : https://prove2.me/theorems/fe6f7fb4-e165-5ccf-911e-dd38a5e3a0d4
-- title:
--   KLift: lift coeffs
-- statement:
--   The KLift construction uses the lift coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftQuasiLogarithmAlongPdThickening.lean#L215-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftQuasiLogarithmAlongPdThickening.lean#L215-L247

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.KLift
variable {p : ℕ} [hp : Fact p.Prime] {B O Q C : Type} [CommRing B] [CommRing Q] [CommRing O]
  [Algebra B Q] [CommRing C] [Algebra O C] {θ : B →+* O} (F : IsFrame p Q θ)
  (G : IsFrame p C (RingHom.id O)) {Θ : Q →+* C}
  (hΘ : ∀ b, Θ (algebraMap B Q b) = algebraMap O C (θ b))
include F G hΘ

theorem GlobalTheory.QLog.KLift.lift_coeffs {d : ℕ} (g : MvPowerSeries (Fin d) C) (w : Fin d → B)
    (hgD : DIn (⊤ : Ideal O) g) (hg0 : constantCoeff g = 0)
    (hw : ∀ i, lin g i = algebraMap O C (θ (w i))) :
    ∃ f₀ : MvPowerSeries (Fin d) Q, constantCoeff f₀ = 0 ∧ DIn (⊤ : Ideal B) f₀ ∧ map Θ f₀ = g ∧
      ∀ i, lin f₀ i = algebraMap B Q (w i) := by sorry
