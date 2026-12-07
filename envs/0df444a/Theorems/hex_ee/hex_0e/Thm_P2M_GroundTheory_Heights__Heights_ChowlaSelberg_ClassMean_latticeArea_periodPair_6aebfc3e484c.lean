-- Prove2me | Theorems.hex_ee.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_latticeArea_periodPair_6aebfc3e484c
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_latticeArea_periodPair_6aebfc3e484c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:59.659755+00:00
-- url     : https://prove2.me/theorems/ee0e9cde-0655-5a2f-be3a-93c2700a0b0f
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean lattice Area period Pair 6aebfc3e484c: P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean lattice Area period Pair 6aebfc3e484c
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean lattice Area period Pair 6aebfc3e484c construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Class Mean lattice Area period Pair 6aebfc3e484c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PClassMean.lean#L24-L29

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_f3.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassMean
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic Filter Topology
open scoped nonZeroDivisors Real ModularForm UpperHalfPlane
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.ClassMean

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_latticeArea_periodPair_6aebfc3e484c (L : PeriodPair) :
    latticeArea L.lattice = |L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ClassMean».«latticeArea_periodPair» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassMean_latticeArea_periodPair_6aebfc3e484c
