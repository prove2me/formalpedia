-- Prove2me | Theorems.hex_f4.hex_04.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_le_height
-- name    : GroundTheory.Automorphic.GJGlobal.infNorm_le_height
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:19:17.306621+00:00
-- url     : https://prove2.me/theorems/f4049dd3-d964-5fa2-bcc4-06deeb4d7f72
-- title:
--   GJGlobal: inf Norm le height
-- statement:
--   The GJGlobal construction uses the inf Norm le height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L40-L47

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

theorem GroundTheory.Automorphic.GJGlobal.infNorm_le_height (g : AdelicGLn.AdelicGL K n) :
    infNorm (g : Matrix (Fin n) (Fin n) 𝔸[K]) ≤
      (n * n * Fintype.card (InfinitePlace K) : ℝ) * AutomorphicForm.height g := by sorry
