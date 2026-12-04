-- Prove2me | Theorems.hex_f2.hex_a1.Thm_GlobalTheory_Mem_PsiExist_psi_exists
-- name    : GlobalTheory.Mem.PsiExist.psi_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:10:28.26632+00:00
-- url     : https://prove2.me/theorems/f2a16419-d977-5edf-a8f3-b3af37c98b8d
-- title:
--   Psi Exist: psi exists
-- statement:
--   The Psi Exist construction uses the psi exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsResidueCharPow.lean#L293-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsResidueCharPow.lean#L293-L356

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCOfModEqOne
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_8f.hex_50.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsPrimitiveRootTorsionOrder
import Definitions.hex_8d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueCharPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PsiExist
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
open Classical

theorem GlobalTheory.Mem.PsiExist.psi_exists : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (l : ℕ), l.Prime → ∀ T : Finset ℕ, 0 ∉ T → ∃ (Q : Finset (HeightOneSpectrum (𝓞 H.E))) (ψ : HChar H.E), Q.Nonempty ∧ IsPsi (H := H) l Q ψ ∧ SplitsCompletely (H := H) Q ∧ ∀ v ∈ Q, ∀ p ∈ T, ¬ OverP H p v := by sorry
