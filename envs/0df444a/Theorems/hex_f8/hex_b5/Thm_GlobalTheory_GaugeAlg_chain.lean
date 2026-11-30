-- Prove2me | Theorems.hex_f8.hex_b5.Thm_GlobalTheory_GaugeAlg_chain
-- name    : GlobalTheory.GaugeAlg.chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T00:13:41.579335+00:00
-- url     : https://prove2.me/theorems/f8b5dd20-8a3b-55c9-b078-22f269b07f48
-- title:
--   Gauge Alg: chain
-- statement:
--   The Gauge Alg construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L338-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoboundaryOfInvariantUnitaryStepConstants.lean#L338-L357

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
variable {E : Type} [Field E] [CharZero E] {s : E →+* E}

theorem GlobalTheory.GaugeAlg.chain (hs : ∀ x, s (s x) = x) {n : ℕ} {a a' : E} {J₁ J₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) E}
    (h₁ : HN s (blk a J₁)) (h : Cong s (blk a J₁) (blk a' J₂)) :
    ∃ (a'' : E) (J₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) E), Cong s (blk a J₁) (blk a'' J₃) ∧
      Adj s a J₁ a'' J₃ ∧ Adj s a' J₂ a'' J₃ := by sorry
