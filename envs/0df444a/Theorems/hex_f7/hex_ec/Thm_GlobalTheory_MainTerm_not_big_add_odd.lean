-- Prove2me | Theorems.hex_f7.hex_ec.Thm_GlobalTheory_MainTerm_not_big_add_odd
-- name    : GlobalTheory.MainTerm.not_big_add_odd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:41:18.463267+00:00
-- url     : https://prove2.me/theorems/f7ecb90b-68c4-56a7-88e7-38db73470671
-- title:
--   Main Term: not big add odd
-- statement:
--   The Main Term construction uses the not big add odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/RowDataMainTermNormalFormAndLevelOne.lean#L81-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/RowDataMainTermNormalFormAndLevelOne.lean#L81-L96

import Mathlib
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TwoMulChainStartIndexAddOneOfOdd
import Definitions.hex_61.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PowerSemilinearRankNullityModMaxIdealStatement
import Definitions.hex_f7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ChainStepKernelRankLeModMaxIdealStatement
import Definitions.hex_8c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IndependentModFirstCoeffChainLastStepStatement
import Definitions.hex_6a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PairingKernelLeOfSaturatedSubmoduleStatement
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsUnimodularMulEqNegOfIndependentModMaximalStatement
import Definitions.hex_16.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CoeffLeafGaugeSubMainTermEqZeroOnFirstAxisStatement
import Definitions.hex_5d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LeafCoordinateWeightNonnegOfAdaptedChainDataStatement
import Definitions.hex_4b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ZetaSeriesLeafMainTermCurveSystemStatement
import Definitions.hex_58.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightGaugeSubMainTermLeafStatement
import Definitions.hex_14.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeSubMainTermIntegralLowBidegreeStatement
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RowDataAdaptedChainDataStatement
import Definitions.hex_f0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RowDataMainTermNormalFormAndLevelOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.MainTerm Classical
open Formalism.BaseCaseIdentities (Data Kn s0)
noncomputable section
open GlobalTheory GlobalTheory.MainTerm
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type}
  [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]

theorem GlobalTheory.MainTerm.not_big_add_odd (X : RowData C V d I J) (hA : X.Alt) (g : Fin 2) (a : ZMod d)
    (hb : X.big g a) {i : ℕ} (hi : Odd i) : ¬ X.big g (a + (i : ZMod d)) := by sorry
