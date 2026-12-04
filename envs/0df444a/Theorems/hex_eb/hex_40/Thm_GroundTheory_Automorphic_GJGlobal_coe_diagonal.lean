-- Prove2me | Theorems.hex_eb.hex_40.Thm_GroundTheory_Automorphic_GJGlobal_coe_diagonal
-- name    : GroundTheory.Automorphic.GJGlobal.coe_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:46:14.261981+00:00
-- url     : https://prove2.me/theorems/eb405062-c5d8-5d23-98c4-9042dbcd9b77
-- title:
--   GJGlobal: coe diagonal
-- statement:
--   The GJGlobal construction uses the coe diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalDefs.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalDefs.lean#L24-L29

import Mathlib
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField ComplexConjugate
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.coe_diagonal (γ : GL (Fin n) K) :
    ((AdelicGLn.diagonal K n γ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) =
      ratMat (γ : Matrix (Fin n) (Fin n) K) := by sorry
