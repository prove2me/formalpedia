-- Prove2me | Theorems.hex_fa.hex_cb.Thm_GlobalTheory_DblUnitaryBox_exists_scalar
-- name    : GlobalTheory.DblUnitaryBox.exists_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:17:28.266954+00:00
-- url     : https://prove2.me/theorems/facb321f-a4aa-5eef-a5db-cd49fd07af82
-- title:
--   Dbl Unitary Box: exists scalar
-- statement:
--   The Dbl Unitary Box construction uses the exists scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLatticeTheta.lean#L145-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairLatticeTheta.lean#L145-L152

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_c6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergInvariantAdmissibleFormEqMulDiagonalInStatement
import Definitions.hex_d4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompGlInvHaar
import Definitions.hex_92.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingEquivariant
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramOfHermitianSelfDualLatticeSpace
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumHeisenbergLine
import Definitions.hex_e1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenDoubledCoordsProductFunction
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeTheta
import Theorems.hex_e1.hex_3d.Thm_GlobalTheory_FinWeilForm_exists_scalar
import Theorems.hex_89.hex_72.Thm_GlobalTheory_IdemModTwo_SplitAt_exists_scalar
import Theorems.hex_ec.hex_a4.Thm_GlobalTheory_SplitCentral_exists_scalar
import Theorems.hex_16.hex_91.Thm_GlobalTheory_ThetaScalar_exists_scalar
import Theorems.hex_e5.hex_dc.Thm_GlobalTheory_VacuumEven_exists_scalar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblUnitaryBox
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {M : Type} [AddCommGroup M] [Module (AF F) M]
  {Bf : M → M → AF F}
attribute [local instance] measTup borelTup

theorem GlobalTheory.DblUnitaryBox.exists_scalar {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (d : Darboux Bf κ) (T : Module.End ℂ ((κ → AF F) → ℂ))
    (a : M → M) (hadm : ∀ l ∈ (adeleClass F).adm κ, l ∘ₗ T ∈ (adeleClass F).adm κ)
    (himpl : ∀ w, ∀ φ ∈ schA F κ, T (d.rho ψ w φ) = d.rho ψ (a w) (T φ))
    (hY : ∀ w, (d.e w).1 = 0 → (d.e (a w)).1 = 0) : ∃ c : ℂ, ∀ φ ∈ schA F κ, T φ 0 = c * φ 0 := by sorry
