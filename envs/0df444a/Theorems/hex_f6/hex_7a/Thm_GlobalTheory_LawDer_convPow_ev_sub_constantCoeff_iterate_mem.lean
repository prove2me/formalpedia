-- Prove2me | Theorems.hex_f6.hex_7a.Thm_GlobalTheory_LawDer_convPow_ev_sub_constantCoeff_iterate_mem
-- name    : GlobalTheory.LawDer.convPow_ev_sub_constantCoeff_iterate_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:31:20.645871+00:00
-- url     : https://prove2.me/theorems/f67aa1ff-ebf6-5e9a-87e7-15a6899dc2df
-- title:
--   Law Der: conv Pow ev sub constant Coeff iterate mem
-- statement:
--   The Law Der construction uses the conv Pow ev sub constant Coeff iterate mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvPowOfConvSubConstantCoeffInvariantDerivation.lean#L17-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvPowOfConvSubConstantCoeffInvariantDerivation.lean#L17-L42

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CounitFormalChartEvSubConstantCoeffDvdStatement
import Definitions.hex_4c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComulChartSubSubstMemPSmulStatement
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPairingChartPartialDerivativeModMaxStatement
import Definitions.hex_38.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowOfConvSubConstantCoeffInvariantDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
  GlobalTheory.LawDer TensorProduct
open GlobalTheory GlobalTheory.LawDer

theorem GlobalTheory.LawDer.convPow_ev_sub_constantCoeff_iterate_mem : ∀ (p : ℕ) (O : Type) [CommRing O]
    (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (n : ℕ) (m : Ideal O), (p : O) ∈ m →
    ∀ (u : Fin d → O) (φ : G.dual.A n), (∀ F, φ (c.ev n F) - ∑ i, u i * lin F i ∈ m) →
    ∀ (k : ℕ) (F : MvPowerSeries (Fin d) O),
      (φ ^ k) (c.ev n F) - constantCoeff ((invDer c.μ u)^[k] F) ∈ m := by sorry
