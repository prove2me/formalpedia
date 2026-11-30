-- Prove2me | Theorems.hex_e8.hex_27.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartForms_isFormSystem_ofObjects_c02bb661c560
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartForms_isFormSystem_ofObjects_c02bb661c560
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:29:04.903969+00:00
-- url     : https://prove2.me/theorems/e8278075-d399-57f4-a928-d71293a4c6c8
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Forms is Form System of Objects c02bb661c560: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Ch
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Forms is Form System of Objects c02bb661c560 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close Chart Forms is Form System of Objects c02bb661c560 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L97-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean#L97-L106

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
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartForms
variable {D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartForms_isFormSystem_ofObjects_c02bb661c560 {D : Heights.AddBlockData P} (G : ChartForms (ofObjects D)) :
    D.IsFormSystem G.d G.g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«ChartForms».«isFormSystem_ofObjects» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartForms_isFormSystem_ofObjects_c02bb661c560
