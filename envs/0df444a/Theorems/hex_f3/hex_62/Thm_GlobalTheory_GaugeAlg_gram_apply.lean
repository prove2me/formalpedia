-- Prove2me | Theorems.hex_f3.hex_62.Thm_GlobalTheory_GaugeAlg_gram_apply
-- name    : GlobalTheory.GaugeAlg.gram_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:13:41.464075+00:00
-- url     : https://prove2.me/theorems/f362a9cd-2944-5a19-a0e5-1526e00dffa6
-- title:
--   Gauge Alg: gram apply
-- statement:
--   The Gauge Alg construction uses the gram apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L79-L82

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

theorem GlobalTheory.GaugeAlg.gram_apply {n m : ℕ} (J : Matrix (Fin n) (Fin n) E) (P Q : Matrix (Fin n) (Fin m) E)
    (i j : Fin m) : (cT s P * J * Q) i j = hform s J (fun k => P k i) (fun k => Q k j) := by sorry
