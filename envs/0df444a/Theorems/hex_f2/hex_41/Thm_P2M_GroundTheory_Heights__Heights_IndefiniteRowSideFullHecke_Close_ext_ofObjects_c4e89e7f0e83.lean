-- Prove2me | Theorems.hex_f2.hex_41.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ext_ofObjects_c4e89e7f0e83
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ext_ofObjects_c4e89e7f0e83
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:30:44.088879+00:00
-- url     : https://prove2.me/theorems/f24170a3-d75b-5aaf-abf5-cec77586643a
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close ext of Objects c4e89e7f0e83: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close ext of Objects c4e89e7f0e
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close ext of Objects c4e89e7f0e83 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close ext of Objects c4e89e7f0e83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/MapCompExtMap.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/MapCompExtMap.lean#L32-L45

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_b9.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_MapCompExtMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ext_ofObjects_c4e89e7f0e83 (D : Heights.AddBlockData P) :
    (AddBlockData.ofObjects D).ext = D.extIdeal := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«ext_ofObjects» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ext_ofObjects_c4e89e7f0e83
