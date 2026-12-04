-- Prove2me | Theorems.hex_e6.hex_1d.Thm_GroundTheory_Automorphic_UnitaryAdmissible_aeval_laplacian_sliceL_eq_zero
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.aeval_laplacian_sliceL_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:43:54.860564+00:00
-- url     : https://prove2.me/theorems/e61dc9bc-b42b-57aa-890e-0abd99d52ff0
-- title:
--   Unitary Admissible: aeval laplacian slice L eq zero
-- statement:
--   The Unitary Admissible construction uses the aeval laplacian slice L eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspFinite.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspFinite.lean#L23-L37

import Mathlib
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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
open GroundTheory.Automorphic.UnitaryAdmissible
open MeasureTheory Filter Topology NumberField AutomorphicForm CuspidalSpectrum Reduction RightCosetSpace
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n

theorem GroundTheory.Automorphic.UnitaryAdmissible.aeval_laplacian_sliceL_eq_zero {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (isExpLieAlgebra K n).lieSubalgebra) (P : Polynomial ℂ) {φ : cuspForms K n}
    (hφ : Polynomial.aeval (uActionCusp K n (laplacianU K n b)) P φ = 0) (g : AdelicGLn.AdelicGL K n) :
    Polynomial.aeval ((isExpLieAlgebra K n).laplacian (F := ℂ) b) P
      (sliceL g ⟨(φ : AdelicGLn.AdelicGL K n → ℂ), φ.2.1.isSmooth.1⟩) = 0 := by sorry
