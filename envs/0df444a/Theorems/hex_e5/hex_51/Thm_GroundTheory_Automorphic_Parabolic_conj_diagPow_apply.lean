-- Prove2me | Theorems.hex_e5.hex_51.Thm_GroundTheory_Automorphic_Parabolic_conj_diagPow_apply
-- name    : GroundTheory.Automorphic.Parabolic.conj_diagPow_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:52:54.995672+00:00
-- url     : https://prove2.me/theorems/e5517a25-4704-510c-9ccb-b37d31d6596d
-- title:
--   Parabolic: conj diag Pow apply
-- statement:
--   The Parabolic construction uses the conj diag Pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L365-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L365-L373

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {γ T : _} {U : Subgroup (GL (Fin n) F)}

theorem GroundTheory.Automorphic.Parabolic.conj_diagPow_apply (ν : Fin n → ℤ) (g : GL (Fin n) F) (i j : Fin n) :
    ((diagPow F n ν)⁻¹ * g * diagPow F n ν : GL (Fin n) F) i j =
      (GLnLocal.uniformizer F : F) ^ (-(ν i - ν j)) * g i j := by sorry
