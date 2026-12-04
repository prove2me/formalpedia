-- Prove2me | Theorems.hex_ef.hex_d2.Thm_GlobalTheory_KerStd_AdBas_int_sum
-- name    : GlobalTheory.KerStd.AdBas.int_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:20:49.462781+00:00
-- url     : https://prove2.me/theorems/efd24535-c823-5a9c-9cb6-42f814d72bee
-- title:
--   Ad Bas: int sum
-- statement:
--   The Ad Bas construction uses the int sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsStandardBasesLatticeAtPlaceOfAdaptedBases.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsStandardBasesLatticeAtPlaceOfAdaptedBases.lean#L145-L147

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEqStatement
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.AdBas
open GlobalTheory.JetTieCompare
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.KerStd.AdBas.int_sum {n : ℕ} (r c : Fin n → ℂ_[p]) (hr : ∀ k, ‖r k‖ ≤ 1) (hc : ∀ k, ‖c k‖ ≤ 1) :
    ‖∑ k, r k * c k‖ ≤ 1 := by sorry
