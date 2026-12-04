-- Prove2me | Theorems.hex_e5.hex_07.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_of_smul
-- name    : GroundTheory.PAdicHodge.PhiModule.isPhiModule_of_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:31.919798+00:00
-- url     : https://prove2.me/theorems/e50703bb-07c8-5589-a689-e579ad036197
-- title:
--   Phi Module: is Phi Module of smul
-- statement:
--   The Phi Module construction uses the is Phi Module of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L55-L61

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {R : Type*} [CommRing R] {φ : R →+* R}

theorem GroundTheory.PAdicHodge.PhiModule.isPhiModule_of_smul [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] {Ψ : M →ₛₗ[φ] M} {c : R} (h : IsPhiModule (c • Ψ)) : IsPhiModule Ψ := by sorry
