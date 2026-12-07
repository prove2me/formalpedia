-- Prove2me | Theorems.hex_e4.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_le_and_relIndex_ae22fb5183b3
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_le_and_relIndex_ae22fb5183b3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:31.12648+00:00
-- url     : https://prove2.me/theorems/e4ecfbcd-b604-5650-b81c-3699119e4266
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg le and rel Index ae22fb5183b3: P2 M Ground Theory Heights  Heights Chowla Selberg le and rel Index ae22fb5183b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg le and rel Index ae22fb5183b3 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg le and rel Index ae22fb5183b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L45-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L45-L98

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace Module GroundTheory.Global GroundTheory.Global.Elliptic FractionalIdeal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_le_and_relIndex_ae22fb5183b3 (L : PeriodPair) (hL : latticeEnd L = cmRing σ) (𝔭 : (Ideal (𝓞 K))⁰)
    (L' : PeriodPair)
    (hL' : L'.lattice = idealLattice σ ↑(FractionalIdeal.mk0 K 𝔭)⁻¹ * L.lattice) :
    L.lattice ≤ L'.lattice ∧
      L.lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup =
        Ideal.absNorm (𝔭 : Ideal (𝓞 K)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«le_and_relIndex» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_le_and_relIndex_ae22fb5183b3
