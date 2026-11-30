-- Prove2me | Theorems.hex_fc.hex_00.Thm_GlobalTheory_GaugeAlg_gram_inv
-- name    : GlobalTheory.GaugeAlg.gram_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:13:41.666838+00:00
-- url     : https://prove2.me/theorems/fc009ad2-9df6-5b60-abdc-3f327b743354
-- title:
--   Gauge Alg: gram inv
-- statement:
--   The Gauge Alg construction uses the gram inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L95-L99

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_56.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoboundaryOfInvariantUnitaryStepConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeAlg
open Matrix Formalism.UG
variable {E : Type} [Field E] (s : E →+* E)
variable {s}

theorem GlobalTheory.GaugeAlg.gram_inv {n : ℕ} {J P : Matrix (Fin n) (Fin n) E} (hP : P.det ≠ 0) :
    cT s P⁻¹ * (cT s P * J * P) * P⁻¹ = J := by sorry
