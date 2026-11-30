-- Prove2me | Theorems.hex_f5.hex_97.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_toReal_apply_731637baed9f
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_toReal_apply_731637baed9f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:55:46.766777+00:00
-- url     : https://prove2.me/theorems/f597889c-70d9-5695-91a7-7f6c7a0d7f8f
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison to Real apply 731637baed9f: P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison to Real apply
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison to Real apply 731637baed9f construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison to Real apply 731637baed9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/DivisionPairOfAdelicFormsFaceColumnsData.lean#L153-L157

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
omit [NumberField F] [IsTotallyReal F] [IsTotallyComplex E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_toReal_apply_731637baed9f (V : IndefiniteRowSideFullHecke.FiniteCovolume.HermSpace E N)
    (g : IndefiniteRowSideFullHecke.FiniteCovolume.unitaryGroup V) (w : InfinitePlace E) :
    ((IndefiniteRowSideFullHecke.FiniteCovolume.toReal V g : IndefiniteRowSideFullHecke.FiniteCovolume.RealPts V) :
      InfinitePlace E → GL (Fin N) ℂ) w = Matrix.GeneralLinearGroup.map w.embedding (g : GL (Fin N) E) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«HermitianSpaceComparison».«toReal_apply» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_toReal_apply_731637baed9f
