-- Prove2me | Theorems.hex_ef.hex_fe.Thm_GlobalTheory_CMKernel_isotropic_of_sum
-- name    : GlobalTheory.CMKernel.isotropic_of_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:47:52.318611+00:00
-- url     : https://prove2.me/theorems/effe9b29-40d7-5be8-aab0-1b9f78bd3824
-- title:
--   CMKernel: isotropic of sum
-- statement:
--   The CMKernel construction uses the isotropic of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSigFramesOfIsotropic.lean#L147-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSigFramesOfIsotropic.lean#L147-L186

import Mathlib
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Definitions.hex_16.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearPatPoint
import Definitions.hex_6c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateInclusionRaynaudExtensionAlgebraicPoint
import Definitions.hex_19.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_56.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDvrExtensionForMonicFamily
import Definitions.hex_51.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesOfIsotropic
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.PointMap GlobalTheory.FlatCM GlobalTheory.PointSig GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CMKernel
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type}
  [CommRing O] [Algebra O C] [hO : Fact ¬IsUnit (ℓ : O)] [IsAdicComplete (Ideal.span {(ℓ : O)}) O] [Algebra ℤ_[ℓ] O]
  [Algebra ℤ_[ℓ] C] [IsScalarTower ℤ_[ℓ] O C] {Λ : Type} [CommRing Λ] [StarRing Λ]
variable (P : Point ℓ v O Λ)

theorem GlobalTheory.CMKernel.isotropic_of_sum {A A' B : Point ℓ v O Λ} {p q : ℕ} (φ : Fin p → (A.V →ₗ[C] B.V)) (φ' : Fin q → (A'.V →ₗ[C] B.V))
    (hA : CokernelBound A) (hA' : CokernelBound A') (hB : CokernelBound B) (hg : B.A.g = p * A.A.g + q * A'.A.g)
    (hφ : ∀ a x, ∃ z, B.bLie z = φ a (A.bLie x)) (hφ' : ∀ a x, ∃ z, B.bLie z = φ' a (A'.bLie x))
    (hinj : Function.Injective fun z : (Fin p → A.V) × (Fin q → A'.V) => ∑ k, φ k (z.1 k) + ∑ k, φ' k (z.2 k))
    {g : Matrix (Fin p) (Fin p) Λ} {g' : Matrix (Fin q) (Fin q) Λ}
    (h₁ : ∀ a b x y, B.pairV (φ a x) (φ b y) = A.pairV (A.actV (g a b) x) y)
    (h₂ : ∀ a b x y, B.pairV (φ' a x) (φ' b y) = A'.pairV (A'.actV (g' a b) x) y)
    (h₃ : ∀ a b x y, B.pairV (φ a x) (φ' b y) = 0)
    (iA : ∀ x ∈ Submodule.span C (Set.range A.bLie), ∀ y ∈ Submodule.span C (Set.range A.bLie), A.pairV x y = 0)
    (iA' : ∀ x ∈ Submodule.span C (Set.range A'.bLie), ∀ y ∈ Submodule.span C (Set.range A'.bLie), A'.pairV x y = 0) :
    ∀ x ∈ Submodule.span C (Set.range B.bLie), ∀ y ∈ Submodule.span C (Set.range B.bLie), B.pairV x y = 0 := by sorry
