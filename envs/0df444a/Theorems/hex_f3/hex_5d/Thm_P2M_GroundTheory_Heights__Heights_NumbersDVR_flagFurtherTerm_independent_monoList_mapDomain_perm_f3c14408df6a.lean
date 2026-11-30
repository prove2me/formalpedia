-- Prove2me | Theorems.hex_f3.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_monoList_mapDomain_perm_f3c14408df6a
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_monoList_mapDomain_perm_f3c14408df6a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:49:28.387248+00:00
-- url     : https://prove2.me/theorems/f35dacf7-633e-5de6-aaa8-601f0d51c155
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent mono List map Domain perm f3c14408df6a: P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent mono
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent mono List map Domain perm f3c14408df6a construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent mono List map Domain perm f3c14408df6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L187-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L187-L192

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_monoList_mapDomain_perm_f3c14408df6a {m r : ℕ} {A : Type*} (deg : Fin r → A) (e : Fin m → Fin r)
    (ν : Fin m →₀ ℕ) :
    (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.monoList deg (Finsupp.mapDomain e ν)).Perm
      (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.monoList (deg ∘ e) ν) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagFurtherTerm_independent».«monoList_mapDomain_perm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_monoList_mapDomain_perm_f3c14408df6a
