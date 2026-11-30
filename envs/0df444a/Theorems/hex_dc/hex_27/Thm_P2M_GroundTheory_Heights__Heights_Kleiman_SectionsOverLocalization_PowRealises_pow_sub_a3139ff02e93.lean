-- Prove2me | Theorems.hex_dc.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_pow_sub_a3139ff02e93
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_pow_sub_a3139ff02e93
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:32:04.142745+00:00
-- url     : https://prove2.me/theorems/dc274ed2-dc8f-5463-8fd4-781713b0869b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises pow sub a3139ff02e93: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises pow sub a3
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises pow sub a3139ff02e93 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises pow sub a3139ff02e93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistModNatMul.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistModNatMul.lean#L52-L57

import Mathlib
import Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
import Definitions.hex_1b.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherRest
import Definitions.hex_7d.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTail
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_46.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_Away_pow_sub_af11ca77aee4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_pow_sub_a3139ff02e93 (Q : Kleiman.SubSystem F x Ω) (I : Kleiman.Chart x) :
    ∀ p : ℕ, (Q.pow p).sub I = Q.sub I ^ p
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«PowRealises».«pow_sub» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_pow_sub_a3139ff02e93
