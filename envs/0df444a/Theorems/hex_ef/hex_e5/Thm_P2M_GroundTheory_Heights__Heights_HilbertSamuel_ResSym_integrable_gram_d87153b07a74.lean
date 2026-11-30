-- Prove2me | Theorems.hex_ef.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integrable_gram_d87153b07a74
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integrable_gram_d87153b07a74
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:21.179398+00:00
-- url     : https://prove2.me/theorems/efe5dd46-6dfc-56bd-9499-9aafc5c4a11a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym integrable gram d87153b07a74: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym integrable gram d87153b07a74
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym integrable gram d87153b07a74 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym integrable gram d87153b07a74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L44-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L44-L71

import Mathlib
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.AnForm.M
open scoped ENNReal ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integrable_gram_d87153b07a74 (d : HSMDatum D Ω κ) {n r : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ}
    (hb : ∀ k, ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b k = map (Int.castRingHom ℚ) f)
    (i j : Fin r) :
    Integrable (fun z => starRingEnd ℂ (secFun (b i) z) * secFun (b j) z * (wgt d.m n z : ℂ))
      (symMeasure d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«integrable_gram» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integrable_gram_d87153b07a74
