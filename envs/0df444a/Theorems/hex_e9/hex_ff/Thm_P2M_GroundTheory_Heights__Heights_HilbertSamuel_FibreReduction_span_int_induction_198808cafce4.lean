-- Prove2me | Theorems.hex_e9.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_span_int_induction_198808cafce4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_span_int_induction_198808cafce4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:19:18.148259+00:00
-- url     : https://prove2.me/theorems/e9ff744c-c3b2-4877-b794-a1bbd278b937
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction span int induction 198808cafce4: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction span int induction 198808cafce4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction span int induction 198808cafce4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction span int induction 198808cafce4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L113-L125

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_ee.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_zero_bab5d903878b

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_span_int_induction_198808cafce4 {A : Type*} [AddCommGroup A] (h : Module ℤ A) {s : Set A} {P : A → Prop}
    (mem : ∀ x ∈ s, P x) (zero : P 0) (add : ∀ x x', P x → P x' → P (x + x')) (neg : ∀ x, P x → P (-x))
    {x : A} (hx : x ∈ @Submodule.span ℤ A _ _ h s) : P x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«span_int_induction» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_span_int_induction_198808cafce4
