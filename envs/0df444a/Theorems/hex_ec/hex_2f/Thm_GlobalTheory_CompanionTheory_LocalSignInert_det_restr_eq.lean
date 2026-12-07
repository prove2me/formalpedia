-- Prove2me | Theorems.hex_ec.hex_2f.Thm_GlobalTheory_CompanionTheory_LocalSignInert_det_restr_eq
-- name    : GlobalTheory.CompanionTheory.LocalSignInert.det_restr_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:25:49.122967+00:00
-- url     : https://prove2.me/theorems/ec2fbd38-ff34-557b-a1fc-b1fa0edc8d8e
-- title:
--   Local Sign Inert: det restr eq
-- statement:
--   The Local Sign Inert construction uses the det restr eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHermitianClassFirst.lean#L161-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHermitianClassFirst.lean#L161-L194

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_6e.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_ToComplBijective
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramKernelSignNonsplitBaseChangeEq
import Definitions.hex_e1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormSignatureRealisation
import Definitions.hex_4e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNonsplitSignTotallyPositiveEqOne
import Definitions.hex_f1.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCyclicVectorOfSeparable
import Definitions.hex_73.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianClassFirst
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField PositivityTheory.BCUSide.HermitianLocalForms
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalSignInert
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (Q : SelfRecip E r)
  {k K : Type} [Field k] [Algebra (maximalRealSubfield E) k] [Field K]
  (φ : E →+* K) (cm : k →+* K)
  (hc : ∀ a : maximalRealSubfield E, cm (algebraMap _ k a) = φ (algebraMap _ E a))
  {n : ℕ} (ψ : Fld Q →ₗ[E] (Fin n → E))
variable (j : K ≃+* k ⊗[maximalRealSubfield E] E) (hj : ∀ a e, j.symm (a ⊗ₜ e) = cm a * φ e)
  (A₀ : Matrix (Fin n) (Fin n) E) (hψ : ∀ y, ψ (alpha Q * y) = A₀ *ᵥ ψ y)

theorem GlobalTheory.CompanionTheory.LocalSignInert.det_restr_eq (b : Module.Basis (Fin r) (maximalRealSubfield E) (plus Q)) (B : Module.Basis (Fin r) E (Fld Q))
    (hB : ∀ i, B i = b i) (V : Submodule K (Fin n → K)) (cB : Module.Basis (Fin r) K V)
    (hcB : ∀ i, (cB i : Fin n → K) = φ ∘ ψ (B i)) (M : Matrix (Fin n) (Fin n) K) (hM : ∀ y ∈ V, M *ᵥ y ∈ V)
    (x : k ⊗[maximalRealSubfield E] plus Q)
    (hMx : ∀ t, vecT Q φ cm hc ψ (inclPlus Q k x * t) = M *ᵥ vecT Q φ cm hc ψ t) :
    LinearMap.det (restr M V hM) = cm (Algebra.norm k x) := by sorry
