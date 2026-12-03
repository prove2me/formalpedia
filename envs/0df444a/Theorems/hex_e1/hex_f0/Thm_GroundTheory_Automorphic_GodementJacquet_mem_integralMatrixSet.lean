-- Prove2me | Theorems.hex_e1.hex_f0.Thm_GroundTheory_Automorphic_GodementJacquet_mem_integralMatrixSet
-- name    : GroundTheory.Automorphic.GodementJacquet.mem_integralMatrixSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:02:04.078832+00:00
-- url     : https://prove2.me/theorems/e1f0fc0d-b349-5a2d-aff8-e8cf1eca28e0
-- title:
--   Godement Jacquet: mem integral Matrix Set
-- statement:
--   The Godement Jacquet construction uses the mem integral Matrix Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L114-L116

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.mem_integralMatrixSet {X : Matrix (Fin n) (Fin n) F} :
    X ∈ integralMatrixSet F n ↔ ∀ i j, X i j ∈ 𝒪[F] := by sorry
