-- Prove2me | Theorems.hex_f2.hex_6e.Thm_GroundTheory_Automorphic_GL2Classical_hasDerivAt_entryLift_comp
-- name    : GroundTheory.Automorphic.GL2Classical.hasDerivAt_entryLift_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:57.376208+00:00
-- url     : https://prove2.me/theorems/f26e130a-1802-5fa8-a7a6-1e4cf7df6f79
-- title:
--   GL2 Classical: has Deriv At entry Lift comp
-- statement:
--   The GL2 Classical construction uses the has Deriv At entry Lift comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L33-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ZFinite.lean#L33-L111

import Mathlib
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Definitions.hex_7f.hex_46.Def_GroundTheory_AutomorphicForms_GL2Classical
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing

theorem GroundTheory.Automorphic.GL2Classical.hasDerivAt_entryLift_comp {k : ℤ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.im})
    {m : ℝ → Fin 2 → Fin 2 → ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hm : HasDerivAt m (fun i j => ∑ a, m 0 i a * A a j) 0)
    (hpos : 0 < m 0 0 0 * m 0 1 1 - m 0 0 1 * m 0 1 0) :
    HasDerivAt (fun t => entryLift k F (m t))
      (gl2WeightChar k (A.map (↑)) * entryLift k F (m 0) +
        gl2HolCoeff (A.map (↑)) * entryLiftKappa k F (m 0)) 0 := by sorry
