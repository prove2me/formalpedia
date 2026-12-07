-- Prove2me | Theorems.hex_fd.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_discrRatio_spanSingleton_810d71bed047
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_discrRatio_spanSingleton_810d71bed047
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:07.623379+00:00
-- url     : https://prove2.me/theorems/fd9dbc5e-fed3-5345-917f-7825c0071dcc
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg discr Ratio span Singleton 810d71bed047: P2 M Ground Theory Heights  Heights Chowla Selberg discr Ratio span Singleton 810d71bed047
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg discr Ratio span Singleton 810d71bed047 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg discr Ratio span Singleton 810d71bed047 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L100-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L100-L125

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_discrRatio_spanSingleton_810d71bed047 (L : PeriodPair) (hL : latticeEnd L = cmRing σ) (π : K)
    (hπ : π ≠ 0) (U : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hU : (U : FractionalIdeal (𝓞 K)⁰ K) = spanSingleton (𝓞 K)⁰ π) :
    discrRatio σ L.lattice U = σ π ^ 12 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«discrRatio_spanSingleton» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_discrRatio_spanSingleton_810d71bed047
