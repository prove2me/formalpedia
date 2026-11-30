-- Prove2me | Theorems.hex_e0.hex_96.Thm_GlobalTheory_GaugeAlg_hn_blk
-- name    : GlobalTheory.GaugeAlg.hn_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T00:13:42.872787+00:00
-- url     : https://prove2.me/theorems/e0968eba-50ab-5621-9010-b0a7c96ee6a6
-- title:
--   Gauge Alg: hn blk
-- statement:
--   The Gauge Alg construction uses the hn blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L61-L69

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
variable {n : ℕ} (a b : E) (J K : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.GaugeAlg.hn_blk : HN s (blk a J) ↔ s a = a ∧ a ≠ 0 ∧ HN s J := by sorry
