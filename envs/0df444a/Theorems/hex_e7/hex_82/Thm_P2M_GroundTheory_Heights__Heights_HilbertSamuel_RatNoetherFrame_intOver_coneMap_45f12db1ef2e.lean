-- Prove2me | Theorems.hex_e7.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_intOver_coneMap_45f12db1ef2e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_intOver_coneMap_45f12db1ef2e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:48.055154+00:00
-- url     : https://prove2.me/theorems/e7820d52-7e53-535c-aa25-f002f15a7868
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame int Over cone Map 45f12db1ef2e: P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame int Over cone Map 45f12db1ef2e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame int Over cone Map 45f12db1ef2e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame int Over cone Map 45f12db1ef2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatNoetherFrame.lean#L152-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatNoetherFrame.lean#L152-L169

import Mathlib
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_intOver_coneMap_45f12db1ef2e (x : J → Ω) {r : ℕ} (w : Fin r → Polynomial Ω)
    (hint : ∀ t, IntOver ℚ w (Polynomial.C (x t) * Polynomial.X)) (q : MvPolynomial J ℚ) :
    IntOver ℚ w (coneMap ℚ x q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RatNoetherFrame».«intOver_coneMap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_intOver_coneMap_45f12db1ef2e
