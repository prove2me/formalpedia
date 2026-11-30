-- Prove2me | Theorems.hex_e6.hex_76.Thm_GlobalTheory_CovNum_hsLogRho_bounds
-- name    : GlobalTheory.CovNum.hsLogRho_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:17:59.363401+00:00
-- url     : https://prove2.me/theorems/e676b2f0-8ce2-57b8-af94-dd52d2dc5b8b
-- title:
--   Cov Num: hs Log Rho bounds
-- statement:
--   The Cov Num construction uses the hs Log Rho bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelDegreeRatioLowerBoundRearranged.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelDegreeRatioLowerBoundRearranged.lean#L8-L32

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelDegreeRatioLowerBoundRearranged
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CovNum
open Formalism.NormVectorIdentities.Items

theorem GlobalTheory.CovNum.hsLogRho_bounds (D : ℕ) (n Λ δ h l₀ : ℝ) (hD : 1 ≤ D) (hn : 1 ≤ n) (hΛ : 1 ≤ Λ)
    (hδ : 1 ≤ δ)
    (hl : Real.log Λ + 26 * Real.log (n * D * δ * (1 + Real.log Λ)) ≤ l₀) :
    0 ≤ hsLogRho 26 n D 1 Λ δ h ∧
      hsLogRho 26 n D 1 Λ δ h ≤ l₀ + 26 * Real.log (2 + |h|) := by sorry
