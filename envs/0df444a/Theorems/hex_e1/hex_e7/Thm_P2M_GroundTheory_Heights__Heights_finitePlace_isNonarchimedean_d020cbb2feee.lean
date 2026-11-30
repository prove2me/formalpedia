-- Prove2me | Theorems.hex_e1.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_finitePlace_isNonarchimedean_d020cbb2feee
-- name    : P2M_GroundTheory_Heights__Heights_finitePlace_isNonarchimedean_d020cbb2feee
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:56:32.883316+00:00
-- url     : https://prove2.me/theorems/e1e73f26-375f-5aa0-8ab6-716fefee4872
-- title:
--   P2 M Ground Theory Heights  Heights finite Place is Nonarchimedean d020cbb2feee: P2 M Ground Theory Heights  Heights finite Place is Nonarchimedean d020cbb2feee
-- statement:
--   The P2 M Ground Theory Heights  Heights finite Place is Nonarchimedean d020cbb2feee construction uses the P2 M Ground Theory Heights  Heights finite Place is Nonarchimedean d020cbb2feee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L17-L18

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K : Type*} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_finitePlace_isNonarchimedean_d020cbb2feee (v : FinitePlace K) : IsNonarchimedean (⇑v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«finitePlace_isNonarchimedean» := P2M_GroundTheory_Heights__Heights_finitePlace_isNonarchimedean_d020cbb2feee
