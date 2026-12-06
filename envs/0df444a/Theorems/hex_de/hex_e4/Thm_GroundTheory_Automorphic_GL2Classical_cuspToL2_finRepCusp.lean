-- Prove2me | Theorems.hex_de.hex_e4.Thm_GroundTheory_Automorphic_GL2Classical_cuspToL2_finRepCusp
-- name    : GroundTheory.Automorphic.GL2Classical.cuspToL2_finRepCusp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:49:46.04804+00:00
-- url     : https://prove2.me/theorems/dee49214-ca8d-5849-85a1-2845580cea55
-- title:
--   GL2 Classical: cusp To L2 fin Rep Cusp
-- statement:
--   The GL2 Classical construction uses the cusp To L2 fin Rep Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L58-L71

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GL2Classical.cuspToL2_finRepCusp (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (g : FiniteAdelicGL ℚ 2) :
    ∃ y : Reduction.normOneGL ℚ 2, ∀ ψ ∈ translateSpanCusp f,
      cuspToL2 μ (finRepCusp ℚ 2 g ψ) = cuspRep μ y (cuspToL2 μ ψ) := by sorry
