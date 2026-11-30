-- Prove2me | Theorems.hex_f7.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_finitePlace_monomial_le_182b166de7b5
-- name    : P2M_GroundTheory_Heights__Heights_finitePlace_monomial_le_182b166de7b5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:56:19.607941+00:00
-- url     : https://prove2.me/theorems/f74f4d76-f9d7-51de-b86f-3ddd584483ca
-- title:
--   P2 M Ground Theory Heights  Heights finite Place monomial le 182b166de7b5: P2 M Ground Theory Heights  Heights finite Place monomial le 182b166de7b5
-- statement:
--   The P2 M Ground Theory Heights  Heights finite Place monomial le 182b166de7b5 construction uses the P2 M Ground Theory Heights  Heights finite Place monomial le 182b166de7b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L34-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L34-L52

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

theorem P2M_GroundTheory_Heights__Heights_finitePlace_monomial_le_182b166de7b5 (v : FinitePlace K) (y : Cone n K) {m : Coord n →₀ ℕ} {δ : ι → ℕ}
    (hm : Finsupp.weight (coordDeg n) m = δ) :
    v (∏ p ∈ m.support, y p.1 p.2 ^ m p) ≤ ∏ k, (⨆ i, v (y k i)) ^ δ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«finitePlace_monomial_le» := P2M_GroundTheory_Heights__Heights_finitePlace_monomial_le_182b166de7b5
