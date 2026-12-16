-- Prove2me | Theorems.hex_f8.hex_6f.Thm_GlobalTheory_RedTh_step_chain
-- name    : GlobalTheory.RedTh.step_chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:55:51.758177+00:00
-- url     : https://prove2.me/theorems/f86ffdd0-810a-5499-be48-9f595c1ecfea
-- title:
--   Red Th: step chain
-- statement:
--   The Red Th construction uses the step chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BalancedEntriesBoundedSiegelReduced.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BalancedEntriesBoundedSiegelReduced.lean#L19-L30

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_71.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelUnipotentInverseEntriesBoundedStatement
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedIntMatrixTriangularGramAdjointWeightedSqStatement
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelDomainLowerBlockEqZeroOfLargeGapStatement
import Definitions.hex_ce.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedEntriesBoundedSiegelReduced
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.RedTh

theorem GlobalTheory.RedTh.step_chain {n : ℕ} {d : Fin n → ℝ} (hs : ∀ p q : Fin n, (q : ℕ) = p + 1 → d p ≤ 4 * d q)
    (q : Fin n) : ∀ m (hm : (q : ℕ) + m < n), d q ≤ 4 ^ m * d ⟨q + m, hm⟩ := by sorry
