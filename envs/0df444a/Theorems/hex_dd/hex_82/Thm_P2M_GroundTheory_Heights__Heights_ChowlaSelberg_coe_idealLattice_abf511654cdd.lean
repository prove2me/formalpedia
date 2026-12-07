-- Prove2me | Theorems.hex_dd.hex_82.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_idealLattice_abf511654cdd
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_idealLattice_abf511654cdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:57.938089+00:00
-- url     : https://prove2.me/theorems/dd823e86-86a7-5231-9216-62f0f315a149
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg coe ideal Lattice abf511654cdd: P2 M Ground Theory Heights  Heights Chowla Selberg coe ideal Lattice abf511654cdd
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg coe ideal Lattice abf511654cdd construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg coe ideal Lattice abf511654cdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassEpstein.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassEpstein.lean#L19-L22

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_7b.hex_43.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_DedekindZetaEqSumRealEisenstein
import Definitions.hex_4f.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassPeriodInvConj
import Definitions.hex_27.hex_71.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassReducedParamsNonemptyPf
import Definitions.hex_03.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassEpstein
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_idealLattice_abf511654cdd (σ : K →+* ℂ) (I : FractionalIdeal (𝓞 K)⁰ K) :
    (idealLattice σ I : Set ℂ) = σ '' (I : Set K) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«coe_idealLattice» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_idealLattice_abf511654cdd
