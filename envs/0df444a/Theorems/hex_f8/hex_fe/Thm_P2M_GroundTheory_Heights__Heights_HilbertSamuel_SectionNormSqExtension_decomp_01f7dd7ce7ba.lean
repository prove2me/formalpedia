-- Prove2me | Theorems.hex_f8.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_decomp_01f7dd7ce7ba
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_decomp_01f7dd7ce7ba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:42:31.843156+00:00
-- url     : https://prove2.me/theorems/f8fe3de1-f188-5233-80d4-1929cf7f8cda
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension decomp 01f7dd7ce7ba: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension decomp 01f7dd7ce7ba
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension decomp 01f7dd7ce7ba construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension decomp 01f7dd7ce7ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionNormSqExtension.lean#L29-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionNormSqExtension.lean#L29-L65

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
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
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_decomp_01f7dd7ce7ba (d : (∀ k, ι k) → K → ℕ) (G : (∀ k, ι k) → Fin N → MRing ι) (A : HermLine ι) (m : ℕ)
    (F : Finset (MRing ι × (K → ℕ))) (c₀ : ∀ k, ι k) (x : (Σ k, ι k) → ℂ) :
    ‖ev (chartMon c₀ (d c₀)) x‖ ^ 2 * (Qf d G x + Ef A m F x) =
      Rf d x * ∑ j, ‖ev (G c₀ j) x‖ ^ 2 + Uf d G A m F c₀ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«decomp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_decomp_01f7dd7ce7ba
