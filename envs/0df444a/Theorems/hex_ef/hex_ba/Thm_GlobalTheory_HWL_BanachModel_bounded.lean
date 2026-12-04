-- Prove2me | Theorems.hex_ef.hex_ba.Thm_GlobalTheory_HWL_BanachModel_bounded
-- name    : GlobalTheory.HWL.BanachModel.bounded
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:08:24.281482+00:00
-- url     : https://prove2.me/theorems/efba8a5e-4336-5ff7-aec0-58547de3e995
-- title:
--   Banach Model: bounded
-- statement:
--   The Banach Model construction uses the bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBanachModelTensorAcris.lean#L29-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBanachModelTensorAcris.lean#L29-L61

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_7c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDeRhamFiltrationOfForallAinfLattice
import Definitions.hex_78.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormedAway
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffTensorAcrisWithFrobeniusGaloisStatement
import Definitions.hex_95.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBanachModelTensorAcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.BanachModel

theorem GlobalTheory.HWL.BanachModel.bounded {p : ℕ} (hp : 2 ≤ p) {L N : Type} [NormedField L] [NormedRing N]
    (hL : ‖(p : L)‖ = (p : ℝ)⁻¹) (hm : ∀ x : N, ‖(p : N) * x‖ = (p : ℝ)⁻¹ * ‖x‖) (c : L →+* N)
    (h1 : ∀ x, ‖x‖ ≤ 1 → ‖c x‖ ≤ 1) (x : L) : ‖c x‖ ≤ p * ‖x‖ := by sorry
