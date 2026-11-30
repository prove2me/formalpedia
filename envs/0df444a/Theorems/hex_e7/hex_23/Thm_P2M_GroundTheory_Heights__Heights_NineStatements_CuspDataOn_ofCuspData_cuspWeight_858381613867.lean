-- Prove2me | Theorems.hex_e7.hex_23.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_cuspWeight_858381613867
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_cuspWeight_858381613867
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:26:21.317414+00:00
-- url     : https://prove2.me/theorems/e723024b-9ebc-59dd-bc96-baa73aa8598e
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data cusp Weight 858381613867: P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data cusp Weight 858381
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data cusp Weight 858381613867 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Cusp Data On of Cusp Data cusp Weight 858381613867 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L129-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L129-L129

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_cuspWeight_858381613867 (Cd : CuspData D O abelian₂) : (CuspDataOn.ofCuspData Cd).cuspWeight = Cd.cuspWeight := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«CuspDataOn».«ofCuspData_cuspWeight» := P2M_GroundTheory_Heights__Heights_NineStatements_CuspDataOn_ofCuspData_cuspWeight_858381613867
