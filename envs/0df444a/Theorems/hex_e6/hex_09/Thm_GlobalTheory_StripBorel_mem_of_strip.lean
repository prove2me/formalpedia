-- Prove2me | Theorems.hex_e6.hex_09.Thm_GlobalTheory_StripBorel_mem_of_strip
-- name    : GlobalTheory.StripBorel.mem_of_strip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:09:05.71222+00:00
-- url     : https://prove2.me/theorems/e609fdde-3043-5695-b488-fcf97d0e2426
-- title:
--   Strip Borel: mem of strip
-- statement:
--   The Strip Borel construction uses the mem of strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicStripSetMeasurableReadOnRealPart.lean#L257-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicStripSetMeasurableReadOnRealPart.lean#L257-L270

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_14.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPart
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.StripBorel
variable {D : D7}

theorem GlobalTheory.StripBorel.mem_of_strip (W : HSp D) {ρ : ℕ} {C : Set (GA D W)} (hCinf : C ⊆ GinfC W) {X : Mx D W.rank ρ} {Y : Mx D ρ W.rank}
    (hYX : Y ⬝ X = 1) (h : GA D W) (u : GL (Fin ρ) (AE D)) (hu : u ∈ UX D ρ) (hh : h ∈ strip W (Rgrp W X) C) :
    mt W h⁻¹ ⬝ (X ⬝ u.1) ∈ Sset W C X Y := by sorry
