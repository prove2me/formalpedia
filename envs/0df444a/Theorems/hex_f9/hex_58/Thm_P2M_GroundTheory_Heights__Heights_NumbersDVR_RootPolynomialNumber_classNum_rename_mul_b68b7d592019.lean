-- Prove2me | Theorems.hex_f9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RootPolynomialNumber_classNum_rename_mul_b68b7d592019
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_RootPolynomialNumber_classNum_rename_mul_b68b7d592019
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:10.900157+00:00
-- url     : https://prove2.me/theorems/f958063e-1e53-5aae-8542-bb9a70df56e1
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Root Polynomial Number class Num rename mul b68b7d592019: P2 M Ground Theory Heights  Heights Numbers DVR Root Polynomial Number class Num rename mul b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Root Polynomial Number class Num rename mul b68b7d592019 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Root Polynomial Number class Num rename mul b68b7d592019 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinRootPolyNum.lean#L19-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinRootPolyNum.lean#L19-L39

import Mathlib
import Definitions.hex_44.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitFurther
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_28.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinRootPolyNum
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.RootPolynomialNumber
variable {K : Type} [DecidableEq K] {ι : K → Type}
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_RootPolynomialNumber_classNum_rename_mul_b68b7d592019 {N q : ℕ} (x : Fin N → K → ℤ) (L : Fin q → K → ℤ)
    (G : MvPolynomial (Fin N) ℤ) (Q : MvPolynomial (Fin q) ℤ) (W : Ideal (MRing ι O)) :
    classNum (Sum.elim x L) (rename Sum.inl G * rename Sum.inr Q) [] W =
      ∑ μ ∈ Q.support, Q.coeff μ * classNum x G (classList L μ) W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«RootPolynomialNumber».«classNum_rename_mul» := P2M_GroundTheory_Heights__Heights_NumbersDVR_RootPolynomialNumber_classNum_rename_mul_b68b7d592019
