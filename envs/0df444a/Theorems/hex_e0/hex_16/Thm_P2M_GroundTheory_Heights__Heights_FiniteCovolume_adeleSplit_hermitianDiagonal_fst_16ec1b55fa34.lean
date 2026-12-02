-- Prove2me | Theorems.hex_e0.hex_16.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_adeleSplit_hermitianDiagonal_fst_16ec1b55fa34
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_adeleSplit_hermitianDiagonal_fst_16ec1b55fa34
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T14:29:15.063764+00:00
-- url     : https://prove2.me/theorems/e016d97b-52dc-5f4d-9f51-0ee4cd8ef360
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume adele Split hermitian Diagonal fst 16ec1b55fa34: P2 M Ground Theory Heights  Heights Finite Covolume adele Split hermitian Diagonal fst 16ec1b55fa34
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume adele Split hermitian Diagonal fst 16ec1b55fa34 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume adele Split hermitian Diagonal fst 16ec1b55fa34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PArchimedeanUnitaryEquiv.lean#L233-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PArchimedeanUnitaryEquiv.lean#L233-L245

import Mathlib
import Definitions.hex_81.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicSplit
import Definitions.hex_92.hex_7b.Def_GroundTheory_HeightsAndTheta_Theta_RealPlace
import Definitions.hex_a6.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchimedeanUnitaryEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField NumberField.InfinitePlace GroundTheory.Automorphic GroundTheory.Heights₂.Theta Module Matrix
  Topology TensorProduct NumberField.InfinitePlace.Completion
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] tensorTopology isModuleTopology_tensor isTopologicalRing_tensor
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W] [Module E W]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_adeleSplit_hermitianDiagonal_fst_16ec1b55fa34 (h : HermitianForm F E W) (v : Basis ι E W)
    (γ : h.unitaryGroup) (i j : ι) :
    (((adeleSplit h v (hermitianDiagonal h v γ)).1 : GL ι (InfiniteAdeleRing F ⊗[F] E)) :
      Matrix ι ι (InfiniteAdeleRing F ⊗[F] E)) i j =
      (1 : InfiniteAdeleRing F) ⊗ₜ
        ((unitaryGroupEquivMatrix h v γ : GL ι E) : Matrix ι ι E) i j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«adeleSplit_hermitianDiagonal_fst» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_adeleSplit_hermitianDiagonal_fst_16ec1b55fa34
