-- Prove2me | Theorems.hex_e7.hex_22.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hermLine_pow_metric_3a5cd82fc8d2
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hermLine_pow_metric_3a5cd82fc8d2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:27:45.103377+00:00
-- url     : https://prove2.me/theorems/e722d43e-12d1-4824-b8fd-cfc5155aafff
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close herm Line pow metric 3a5cd82fc8d2: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close herm Line pow metri
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close herm Line pow metric 3a5cd82fc8d2 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close herm Line pow metric 3a5cd82fc8d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L173-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L173-L174

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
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
open MvPolynomial
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
omit [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hermLine_pow_metric_3a5cd82fc8d2 (A : HermLine n) (m : ℕ) (z : Cone n ℂ) :
    (A.pow m).metric z = A.metric z ^ m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«hermLine_pow_metric» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hermLine_pow_metric_3a5cd82fc8d2
