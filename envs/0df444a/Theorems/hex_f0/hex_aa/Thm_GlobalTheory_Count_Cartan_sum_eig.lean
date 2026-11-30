-- Prove2me | Theorems.hex_f0.hex_aa.Thm_GlobalTheory_Count_Cartan_sum_eig
-- name    : GlobalTheory.Count.Cartan.sum_eig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:41:38.778486+00:00
-- url     : https://prove2.me/theorems/f0aab098-bfef-4f61-bcf5-51662858daa1
-- title:
--   Cartan: sum eig
-- statement:
--   The Cartan construction uses the sum eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L16-L35

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}

theorem GlobalTheory.Count.Cartan.sum_eig {A U : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hU : Uᴴ * U = 1) (d : Fin n → ℝ)
    (h : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ i, f (d i) := by sorry
