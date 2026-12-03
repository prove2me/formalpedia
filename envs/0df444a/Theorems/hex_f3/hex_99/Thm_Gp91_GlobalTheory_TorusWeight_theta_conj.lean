-- Prove2me | Theorems.hex_f3.hex_99.Thm_Gp91_GlobalTheory_TorusWeight_theta_conj
-- name    : Gp91.GlobalTheory.TorusWeight.theta_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T19:58:34.526633+00:00
-- url     : https://prove2.me/theorems/f399ab63-6b26-51a6-b02b-459e8c54ec36
-- title:
--   Torus Weight: theta conj
-- statement:
--   The Torus Weight construction uses the theta conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TorusWeightEigenAndRootShift.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TorusWeightEigenAndRootShift.lean#L54-L71

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_60.hex_db.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesProperties
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_16.hex_07.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TorusWeightEigenAndRootShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.TorusWeight
open PI.UpqRep GlobalTheory.DerivedAction
variable {n : Type} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ}

theorem Gp91.GlobalTheory.TorusWeight.theta_conj (h2 : G * G = 1) {g : Matrix n n ℂ} (hu : IsUnit g.det) (hU : gᴴ * G * g = G)
    (Y : Matrix n n ℂ) : g * (G * Yᴴ * G) * g⁻¹ = G * (g * Y * g⁻¹)ᴴ * G := by sorry
