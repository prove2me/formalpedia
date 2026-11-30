-- Prove2me | Theorems.hex_ec.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_toCuspData_ofCuspData_aec9721281a4
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_toCuspData_ofCuspData_aec9721281a4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:20.275672+00:00
-- url     : https://prove2.me/theorems/eca13bb9-fb58-5a78-99f4-50142b9daf01
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On to Cusp Data of Cusp Data aec9721281a4: P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On to Cusp Data of Cusp Data aec9
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On to Cusp Data of Cusp Data aec9721281a4 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On to Cusp Data of Cusp Data aec9721281a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L123-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L123-L123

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
variable {D : ComponentData II Ψ K ι Ω E} {O abelian₂ : Type} [CommRing O] [AddCommGroup abelian₂] [Module O abelian₂]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_toCuspData_ofCuspData_aec9721281a4 (Cd : CuspData D O abelian₂) : (CuspDataOn.ofCuspData Cd).toCuspData = Cd := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«CuspDataOn».«toCuspData_ofCuspData» := P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_toCuspData_ofCuspData_aec9721281a4
