-- Prove2me | Theorems.hex_e4.hex_52.Thm_GroundTheory_Automorphic_GJGlobal_finMat_coe_inv_of_finMat_eq_one
-- name    : GroundTheory.Automorphic.GJGlobal.finMat_coe_inv_of_finMat_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:19:02.509781+00:00
-- url     : https://prove2.me/theorems/e45292b6-d68a-53a1-900e-484d4873d0b3
-- title:
--   GJGlobal: fin Mat coe inv of fin Mat eq one
-- statement:
--   The GJGlobal construction uses the fin Mat coe inv of fin Mat eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L74-L81

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.finMat_coe_inv_of_finMat_eq_one {a : AdelicGLn.AdelicGL K n}
    (ha : finMat (a : Matrix (Fin n) (Fin n) 𝔸[K]) = 1) :
    finMat ((a⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) = 1 := by sorry
