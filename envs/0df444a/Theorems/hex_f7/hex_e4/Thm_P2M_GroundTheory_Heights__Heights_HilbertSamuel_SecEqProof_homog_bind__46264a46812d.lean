-- Prove2me | Theorems.hex_f7.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_homog_bind__46264a46812d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_homog_bind__46264a46812d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:32:30.79513+00:00
-- url     : https://prove2.me/theorems/f7e4d9f9-56f0-4a8d-9d6d-be658d3f3a5c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof homog bind  46264a46812d: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof homog bind  46264a46812d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof homog bind  46264a46812d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof homog bind  46264a46812d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L59-L71

import Mathlib
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SecEqProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_homog_bind__46264a46812d {a : K → ℕ} {N : ℕ} (φ : Fin (N + 1) → MRing ι) (hφ : ∀ j, IsMultiHomog (φ j) a)
    {f : MvPolynomial (Fin (N + 1)) ℤ} {n : ℕ} (hf : f.IsHomogeneous n) :
    IsMultiHomog (bind₁ φ f) (fun k => n * a k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecEqProof».«homog_bind₁» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_homog_bind__46264a46812d
