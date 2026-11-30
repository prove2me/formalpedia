-- Prove2me | Theorems.hex_fb.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_UIData_T_isPotential_92f51d9f194e
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_UIData_T_isPotential_92f51d9f194e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:14:12.313064+00:00
-- url     : https://prove2.me/theorems/fbf4e47a-0660-57de-b749-459c5a3c1d13
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit UIData T is Potential 92f51d9f194e: P2 M Ground Theory Heights  Heights Analytic Limit UIData T is Potential 92f51d9f194e
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit UIData T is Potential 92f51d9f194e construction uses the P2 M Ground Theory Heights  Heights Analytic Limit UIData T is Potential 92f51d9f194e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepB.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepB.lean#L85-L88

import Mathlib
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_80.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepB
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_add_smul levi_zero continuousOn_levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh isPotential_ofFun)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell)
noncomputable section
variable {e : ℕ} {W : Type} [TopologicalSpace W] {A : FinHolAtlas e W}
open GroundTheory.Heights₂.Heights.AnalyticLimit.UIData
variable {D : ℕ} (S : UIData D W)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_UIData_T_isPotential_92f51d9f194e {t : ℝ} (ht : 0 < t) (hℓ : S.ell₀ ≤ ell t) (b : Fin (D + 1)) :
    IsPotential S.A (S.T t b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«UIData».«T_isPotential» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_UIData_T_isPotential_92f51d9f194e
