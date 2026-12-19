-- Prove2me | Theorems.hex_e6.hex_00.Thm_GlobalTheory_T_exists_poly_in_root_of_inertia_cyclotomic_fixed
-- name    : GlobalTheory.T.exists_poly_in_root_of_inertia_cyclotomic_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:40:07.148884+00:00
-- url     : https://prove2.me/theorems/e600f471-82e4-503b-b3df-ee1c5fccec8d
-- title:
--   T: exists poly in root of inertia cyclotomic fixed
-- statement:
--   The T construction uses the exists poly in root of inertia cyclotomic fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPolyInRootOfInertiaCyclotomicFixedStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPolyInRootOfInertiaCyclotomicFixedStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolyInRootOfInertiaCyclotomicFixed
import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_cd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolyInRootOfInertiaCyclotomicFixedStatement
import Theorems.hex_67.hex_80.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_coeffs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_0a.hex_96.Thm_Formalism_L2_SG_Pf_LatEx_coeffs
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_poly_in_root_of_inertia_cyclotomic_fixed : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω) (m : ℕ) (ζ : Ω), IsPrimitiveRoot ζ (l ^ m) → ∀ u : Ω, (∀ s ∈ Ine (F := ℚ) A, cycMod ℚ Ω l m s = 1 → s u = u) → ∃ Q : Polynomial Ω, (∀ x ∈ Q.coeffs, ∀ s ∈ Ine (F := ℚ) A, s x = x) ∧ Q.eval ζ = u := by sorry
