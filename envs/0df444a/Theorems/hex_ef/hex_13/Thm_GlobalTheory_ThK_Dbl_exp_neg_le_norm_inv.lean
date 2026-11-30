-- Prove2me | Theorems.hex_ef.hex_13.Thm_GlobalTheory_ThK_Dbl_exp_neg_le_norm_inv
-- name    : GlobalTheory.ThK.Dbl.exp_neg_le_norm_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:58:21.088333+00:00
-- url     : https://prove2.me/theorems/ef1306b9-8303-5871-87d5-5ab60ce407b8
-- title:
--   Dbl: exp neg le norm inv
-- statement:
--   The Dbl construction uses the exp neg le norm inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ConstHecke.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ConstHecke.lean#L19-L24

import Mathlib
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLEntireAndNonzeroAtOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_59.hex_bc.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_ExistsPrimeAbsNormOfHasDirichletDensity
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_84.hex_e9.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Host (HChar)
open GlobalTheory.CMVal (eulerFactor)
open Neutral.B1 (Ideles diagUnits localIdele)
open ReciprocityTheory.Neutral.Bridge
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.ThK.Dbl.exp_neg_le_norm_inv {z : ℂ} {x : ℝ} (hx : x < 1) (hz : ‖z‖ = x) : Real.exp (-x) ≤ ‖(1 - z)⁻¹‖ := by sorry
