-- Prove2me | Theorems.hex_e7.hex_6a.Thm_QEC_Distillation_KT19VanishingOverhead_kt19SelectedPortDensity_eq_actualMarginal
-- name    : QEC.Distillation.KT19VanishingOverhead.kt19SelectedPortDensity_eq_actualMarginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T04:17:28.52319+00:00
-- url     : https://prove2.me/theorems/e76a391d-aa5d-4f27-8ca0-6225201c65c7
-- title:
--   KT19 Vanishing Overhead: kt19 Selected Port Density eq actual Marginal
-- statement:
--   The next-level density is definitionally the physical singleton marginal
--   of the accepted KT19 output, with the partial trace retained explicitly.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/PrimeQuditProtocol/VanishingOverhead.lean#L1383-L1389
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/PrimeQuditProtocol/VanishingOverhead.lean#L1383-L1389

import Definitions.hex_45.hex_fb.Def_QEC_Distillation_PrimeQuditProtocol_Protocol
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_3e.hex_98.Def_QEC_Coding_ReedSolomon_Punctured
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d1.hex_a3.Def_QEC_Distillation_PrimeQuditProtocol_VanishingOverhead
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.KT19VanishingOverhead
open Semantics
open QEC.Coding
open QEC.Coding.KT19ReedSolomon
open QEC.Distillation.KT19PrimeQuditCSS
open QEC.Distillation.KT19Protocol
open QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS
open Filter Topology
open scoped BigOperators
attribute [local instance]
  QEC.Distillation.KT19PrimeQuditCSS.primeQuditRegisterLabelFintype
attribute [local instance] QEC.Distillation.KT19VanishingOverhead.instKT19VanishingOverheadClassicalDecidable
attribute [local instance] QEC.Distillation.KT19VanishingOverhead.instKT19VanishingOverheadClassicalDecidable
universe u
variable {p l k : Nat} [NeZero p] [Fact p.Prime]

theorem QEC.Distillation.KT19VanishingOverhead.kt19SelectedPortDensity_eq_actualMarginal
    (family : KT19DistillationFamily p l k)
    (mu : ZMod p → ℝ) (hmu_nonneg : ∀ a : ZMod p, 0 ≤ mu a)
    (hmu_sum : ∑ a : ZMod p, mu a = 1) (port : Fin k) :
    kt19SelectedPortDensity family mu hmu_nonneg hmu_sum port =
      kt19SelectedPortActualMarginal family mu hmu_nonneg hmu_sum port := by sorry
