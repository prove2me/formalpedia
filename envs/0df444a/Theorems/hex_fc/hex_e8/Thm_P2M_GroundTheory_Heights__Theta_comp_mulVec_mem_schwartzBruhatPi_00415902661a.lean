-- Prove2me | Theorems.hex_fc.hex_e8.Thm_P2M_GroundTheory_Heights__Theta_comp_mulVec_mem_schwartzBruhatPi_00415902661a
-- name    : P2M_GroundTheory_Heights__Theta_comp_mulVec_mem_schwartzBruhatPi_00415902661a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:20:44.166297+00:00
-- url     : https://prove2.me/theorems/fce8bbe3-78c7-511f-905c-9fe136b412be
-- title:
--   P2 M Ground Theory Heights  Theta comp mul Vec mem schwartz Bruhat Pi 00415902661a: P2 M Ground Theory Heights  Theta comp mul Vec mem schwartz Bruhat Pi 00415902661a
-- statement:
--   The P2 M Ground Theory Heights  Theta comp mul Vec mem schwartz Bruhat Pi 00415902661a construction uses the P2 M Ground Theory Heights  Theta comp mul Vec mem schwartz Bruhat Pi 00415902661a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L116-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourierCoord.lean#L116-L137

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]
variable (M : Matrix κ ι K) (N : Matrix ι κ K)

theorem P2M_GroundTheory_Heights__Theta_comp_mulVec_mem_schwartzBruhatPi_00415902661a (hNM : N * M = 1) (hMN : M * N = 1)
    {F : (κ → 𝔸[K]) → ℂ} (hF : F ∈ schwartzBruhatPi K κ) :
    (fun x ↦ F (M.map (algebraMap K 𝔸[K]) *ᵥ x)) ∈ schwartzBruhatPi K ι := by sorry

alias «GroundTheory».«Heights₂».«Theta».«comp_mulVec_mem_schwartzBruhatPi» := P2M_GroundTheory_Heights__Theta_comp_mulVec_mem_schwartzBruhatPi_00415902661a
