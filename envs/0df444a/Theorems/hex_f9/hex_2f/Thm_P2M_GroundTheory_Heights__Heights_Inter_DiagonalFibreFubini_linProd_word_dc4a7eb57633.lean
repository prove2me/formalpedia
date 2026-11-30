-- Prove2me | Theorems.hex_f9.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_linProd_word_dc4a7eb57633
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_linProd_word_dc4a7eb57633
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:16:48.908543+00:00
-- url     : https://prove2.me/theorems/f92f196f-a3a2-5b23-a303-2e0a7de2fac2
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini lin Prod word dc4a7eb57633: P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini lin Prod word dc4a7eb57633
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini lin Prod word dc4a7eb57633 construction uses the P2 M Ground Theory Heights  Heights Inter Diagonal Fibre Fubini lin Prod word dc4a7eb57633 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean#L33-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreFubini.lean#L33-L55

import Mathlib
import Definitions.hex_b1.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StWWFibrePoly
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.DiagonalFibreFubini
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_linProd_word_dc4a7eb57633 (k i : ℕ) (hik : i < k) :
    wwLinProd k (wordCoef i) = (X 0 - X 1) * X 0 ^ (2 * i) * X 1 ^ (2 * k - 1 - 2 * i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagonalFibreFubini».«linProd_word» := P2M_GroundTheory_Heights__Heights_Inter_DiagonalFibreFubini_linProd_word_dc4a7eb57633
