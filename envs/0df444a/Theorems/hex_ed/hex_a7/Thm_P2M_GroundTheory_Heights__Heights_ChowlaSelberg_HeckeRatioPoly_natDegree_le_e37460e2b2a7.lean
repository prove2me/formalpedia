-- Prove2me | Theorems.hex_ed.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_natDegree_le_e37460e2b2a7
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_natDegree_le_e37460e2b2a7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:03.676598+00:00
-- url     : https://prove2.me/theorems/eda793b6-6d13-5aed-910e-0994e6e6abba
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Poly nat Degree le e37460e2b2a7: P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Poly nat Degree le e37460e2b2a7
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Poly nat Degree le e37460e2b2a7 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Hecke Ratio Poly nat Degree le e37460e2b2a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoly.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PHeckeRatioPoly.lean#L31-L47

import Mathlib
import Definitions.hex_81.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoly
import Definitions.hex_0c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_JPolyLeading
import Definitions.hex_4e.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_HeckeRatioPoleOrders
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
import Definitions.hex_a2.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
import Definitions.hex_99.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PJQExpansion
import Definitions.hex_65.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PIntSeriesRing
import Definitions.hex_06.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PIntSeriesInv
import Definitions.hex_f9.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PDeltaIntSeries
import Definitions.hex_22.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PIntSeriesNorm
import Definitions.hex_6f.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioHolo
import Definitions.hex_9c.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PHeckeRatioPoly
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
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioPoly

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_natDegree_le_e37460e2b2a7 (hA : JPolyLeading.Statement) {Q : ℤ[X]} {m : ℕ} {L : ℂ}
    (h : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ ^ m * aeval (modularJ τ) Q)
      atImInfty (𝓝 L)) :
    Q.natDegree ≤ m ∧ (Q.natDegree = m → (Q.leadingCoeff : ℂ) = L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«HeckeRatioPoly».«natDegree_le» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioPoly_natDegree_le_e37460e2b2a7
