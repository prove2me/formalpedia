-- Prove2me | Theorems.hex_dd.hex_31.Thm_GroundTheory_Automorphic_GL2Classical_heckeModular_toSlashInvariantForm
-- name    : GroundTheory.Automorphic.GL2Classical.heckeModular_toSlashInvariantForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:49:58.067557+00:00
-- url     : https://prove2.me/theorems/dd31944e-072e-5a01-9d9c-b7e5c58eccd1
-- title:
--   GL2 Classical: hecke Modular to Slash Invariant Form
-- statement:
--   The GL2 Classical construction uses the hecke Modular to Slash Invariant Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeOperator.lean#L511-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/HeckeOperator.lean#L511-L512

import Mathlib
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_1b.hex_8d.Def_GroundTheory_AutomorphicForms_HeckeAlgebraLevel
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped Pointwise MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {k : ℤ}
variable (N : ℕ) [NeZero N] (p : ℕ) [NeZero p]
variable [Fact p.Prime]
open scoped Manifold
variable (k)
variable {k}

theorem GroundTheory.Automorphic.GL2Classical.heckeModular_toSlashInvariantForm (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    (heckeModular N p k f).toSlashInvariantForm = heckeSlash N p k f.toSlashInvariantForm := by sorry
