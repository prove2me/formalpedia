-- Prove2me | Theorems.hex_f8.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_pLie_inr_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Top.Model.pLie_inr_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:17:43.665064+00:00
-- url     : https://prove2.me/theorems/f8c3eb9d-2729-579f-9425-25f5626deb41
-- title:
--   Model: p Lie inr zero
-- statement:
--   The Model construction uses the p Lie inr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/DegreeTautologicalLineProjectiveLine.lean#L113-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/DegreeTautologicalLineProjectiveLine.lean#L113-L120

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Model
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.Model.pLie_inr_zero {j : ℕ} (hj : j ≤ N) (τ : Ψ) : (pLie j 0 (Sum.inr τ) : RP Ψ N) = C ((N : ℝ) - j) := by sorry
