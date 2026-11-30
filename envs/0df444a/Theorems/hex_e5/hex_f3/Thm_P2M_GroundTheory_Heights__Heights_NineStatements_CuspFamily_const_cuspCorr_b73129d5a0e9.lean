-- Prove2me | Theorems.hex_e5.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_CuspFamily_const_cuspCorr_b73129d5a0e9
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_CuspFamily_const_cuspCorr_b73129d5a0e9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:21.091704+00:00
-- url     : https://prove2.me/theorems/e5f38802-05e3-5b97-a00c-42f604da06a0
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Cusp Family const cusp Corr b73129d5a0e9: P2 M Ground Theory Heights  Heights Nine Statements Cusp Family const cusp Corr b73129d5a0e9
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Cusp Family const cusp Corr b73129d5a0e9 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Cusp Family const cusp Corr b73129d5a0e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L211-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L211-L211

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
attribute [instance] CuspFamily.fintype CuspFamily.commRing CuspFamily.addCommGroup CuspFamily.module
variable {D : ComponentData II Ψ K ι Ω E} {O abelian₂ : Type} [CommRing O] [AddCommGroup abelian₂] [Module O abelian₂]
variable (Cd : CuspData D O abelian₂) (hXo : D.Xo.Nonempty) (H : HodgeData D)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_CuspFamily_const_cuspCorr_b73129d5a0e9 : (CuspFamily.const Cd hXo).cuspCorr H = LowerBoundFree.cuspCorr H Cd := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«CuspFamily».«const_cuspCorr» := P2M_GroundTheory_Heights__Heights_NineStatements_CuspFamily_const_cuspCorr_b73129d5a0e9
