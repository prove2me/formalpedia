-- Prove2me | Theorems.hex_e5.hex_ad.Thm_GlobalTheory_CycIne_exists_poly_of_fixed
-- name    : GlobalTheory.CycIne.exists_poly_of_fixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:14:08.49167+00:00
-- url     : https://prove2.me/theorems/e5ad8a84-cdd4-5f32-8357-a128faf780e1
-- title:
--   Cyc Ine: exists poly of fixed
-- statement:
--   The Cyc Ine construction uses the exists poly of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPolynomialPrimitiveRootOfCyclotomicInertia.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPolynomialPrimitiveRootOfCyclotomicInertia.lean#L13-L40

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_cd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolyInRootOfInertiaCyclotomicFixedStatement
import Definitions.hex_60.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixedValuationEqZpowPrimeValuationStatement
import Definitions.hex_60.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPrimitiveRootSubOnePowTotientStatement
import Definitions.hex_b0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralPolyOfPrimitiveRootTotallyRamifiedStatement
import Definitions.hex_b1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialPrimitiveRootOfCyclotomicInertia
import Theorems.hex_67.hex_80.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_coeffs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_0a.hex_96.Thm_Formalism_L2_SG_Pf_LatEx_coeffs
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_1f.hex_67.Thm_GlobalTheory_InertiaCycFixed_exists_poly_of_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
open GlobalTheory GlobalTheory.CycIne

theorem GlobalTheory.CycIne.exists_poly_of_fixed : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (m : ℕ) (ζ : Ω), IsPrimitiveRoot ζ (l ^ m) → ∀ u ∈ A, (∀ s ∈ Ine (F := ℚ) A, cycMod ℚ Ω l m s = 1 → s u = u) → ∃ P : Polynomial Ω, (∀ x ∈ P.coeffs, x ∈ A ∧ ∀ s ∈ Ine (F := ℚ) A, s x = x) ∧ P.eval ζ = u := by sorry
