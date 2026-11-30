-- Prove2me | Theorems.hex_f4.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_of_mem_locIn_96237742a742
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_of_mem_locIn_96237742a742
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:20.225742+00:00
-- url     : https://prove2.me/theorems/f4ceb959-b9c7-5fd6-ace9-57efa5b3fd13
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic of mem loc In 96237742a742: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic of m
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic of mem loc In 96237742a742 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Algebraic of mem loc In 96237742a742 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L58-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L58-L75

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_of_mem_locIn_96237742a742 (A : Subalgebra F Ω) (p : Ideal A) [p.IsPrime] {u : Ω}
    (hu : u ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p) : IsAlgebraic A u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isAlgebraic_of_mem_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_of_mem_locIn_96237742a742
