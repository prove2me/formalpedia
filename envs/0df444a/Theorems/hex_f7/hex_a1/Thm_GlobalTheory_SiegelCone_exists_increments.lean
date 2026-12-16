-- Prove2me | Theorems.hex_f7.hex_a1.Thm_GlobalTheory_SiegelCone_exists_increments
-- name    : GlobalTheory.SiegelCone.exists_increments
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:53:41.6941+00:00
-- url     : https://prove2.me/theorems/f7a1a23b-f79a-5eda-81f9-b9c564700f2f
-- title:
--   Siegel Cone: exists increments
-- statement:
--   The Siegel Cone construction uses the exists increments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelGramMemConeIntegerSquares.lean#L79-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelGramMemConeIntegerSquares.lean#L79-L117

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_86.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetSquaresConeOfCompactPosDefStatement
import Definitions.hex_e8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelGramMemConeIntegerSquares
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh
noncomputable section
open GlobalTheory GlobalTheory.SiegelCone

theorem GlobalTheory.SiegelCone.exists_increments {n : ℕ} {d : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ} (hs : GlobalTheory.RedTh.IsSiegel d u) :
    ∃ G : Fin n → ℝ, (∀ k, 0 ≤ G k) ∧ ∀ m, d m = ((4 : ℝ) ^ (m : ℕ))⁻¹ * ∑ k, if k ≤ m then G k else 0 := by sorry
