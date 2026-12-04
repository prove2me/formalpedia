-- Prove2me | Theorems.hex_f4.hex_a3.Thm_P2M_GroundTheory_Automorphic_Anisotropic_compactSpace_unitaryQuotient_of_anisotropic__d868255db1cd
-- name    : P2M_GroundTheory_Automorphic_Anisotropic_compactSpace_unitaryQuotient_of_anisotropic__d868255db1cd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:22.379434+00:00
-- url     : https://prove2.me/theorems/f4a3956b-98a7-57d6-bf54-a6196a73d31d
-- title:
--   P2 M Ground Theory Automorphic Anisotropic compact Space unitary Quotient of anisotropic  d868255db1cd: P2 M Ground Theory Automorphic Anisotropic compact Space unitary Quotient of anisotropic  d86825
-- statement:
--   The P2 M Ground Theory Automorphic Anisotropic compact Space unitary Quotient of anisotropic  d868255db1cd construction uses the P2 M Ground Theory Automorphic Anisotropic compact Space unitary Quotient of anisotropic  d868255db1cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryCompact.lean#L277-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryCompact.lean#L277-L286

import Mathlib
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_2e.hex_6b.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable [NumberField K]
local notation "𝒩'" => Fintype.card (ι × Fin (Module.finrank K E))

theorem P2M_GroundTheory_Automorphic_Anisotropic_compactSpace_unitaryQuotient_of_anisotropic__d868255db1cd (hH : IsUnit H.det)
    (haniso : ∀ ξ : ι → K ⊗[K] E, hermValue K H K ξ = 0 → ξ = 0) :
    CompactSpace (RightCosetSpace (unitaryDiagonal K H).range) := by sorry

alias «GroundTheory».«Automorphic».«Anisotropic».«compactSpace_unitaryQuotient_of_anisotropic'» := P2M_GroundTheory_Automorphic_Anisotropic_compactSpace_unitaryQuotient_of_anisotropic__d868255db1cd
