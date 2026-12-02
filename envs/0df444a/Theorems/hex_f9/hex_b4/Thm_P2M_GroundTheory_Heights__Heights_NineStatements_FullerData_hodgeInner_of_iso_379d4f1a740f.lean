-- Prove2me | Theorems.hex_f9.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeInner_of_iso_379d4f1a740f
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeInner_of_iso_379d4f1a740f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:36:50.499165+00:00
-- url     : https://prove2.me/theorems/f9b47721-4fea-5161-939d-5434f8bbb873
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Fuller Data hodge Inner of iso 379d4f1a740f: P2 M Ground Theory Heights  Heights Nine Statements Fuller Data hodge Inner of iso 379d4f1a740f
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Fuller Data hodge Inner of iso 379d4f1a740f construction uses the P2 M Ground Theory Heights  Heights Nine Statements Fuller Data hodge Inner of iso 379d4f1a740f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean#L174-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean#L174-L180

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexConjugate ComplexOrder
open GroundTheory.Heights₂.Heights.NineStatements.FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeInner_of_iso_379d4f1a740f {z : (Σ k, ι k) → ℂ} (hz : z ∈ D.Xo) {I : Submodule (𝓞 Em) (Fin D.N → Em)}
    (hI : D.herm.IsIso I) {x y : Fin D.N → Em} (hx : x ∈ I) (hy : y ∈ I) :
    D.hodgeInner z x y = ∑ τ, 2 * (∑ c, conj (D.herm.lieComp (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ x c) *
      D.herm.lieComp (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ y c).re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FullerData».«hodgeInner_of_iso» := P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeInner_of_iso_379d4f1a740f
