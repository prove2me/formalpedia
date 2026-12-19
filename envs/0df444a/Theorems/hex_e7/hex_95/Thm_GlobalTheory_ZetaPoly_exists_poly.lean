-- Prove2me | Theorems.hex_e7.hex_95.Thm_GlobalTheory_ZetaPoly_exists_poly
-- name    : GlobalTheory.ZetaPoly.exists_poly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:27:35.619021+00:00
-- url     : https://prove2.me/theorems/e795f562-9611-503a-af63-7861c1cd7707
-- title:
--   Zeta Poly: exists poly
-- statement:
--   The Zeta Poly construction uses the exists poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPolynomialInPrimitiveRootOfInertiaFixed.lean#L12-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPolynomialInPrimitiveRootOfInertiaFixed.lean#L12-L76

import Mathlib
import Definitions.hex_6a.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsDirichletCharacterSmoothed
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixedValuationEqZpowPrimeRatAlgClosureStatement
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialInertiaFixedEvalEqStatement
import Definitions.hex_15.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationZetaSubOnePowTotientStatement
import Definitions.hex_18.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemOfSumMulPowMemOfValuationZpowStatement
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialInPrimitiveRootOfInertiaFixed
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_dc.hex_f2.Thm_GlobalTheory_CycTrace_exists_poly
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_91.hex_f3.Thm_GlobalTheory_SigmaConj_exists_poly
import Theorems.hex_12.hex_64.Thm_GlobalTheory_TorusConst_exists_poly
import Theorems.hex_16.hex_c5.Thm_GlobalTheory_VolPoly_exists_poly
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col

theorem GlobalTheory.ZetaPoly.exists_poly : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (n : ℕ) (ζ : Ω), IsPrimitiveRoot ζ (l ^ n) → ∀ u ∈ A, (∀ s ∈ Ine (F := ℚ) A, s ζ = ζ → s u = u) → ∃ Q : Polynomial Ω, (∀ d, Q.coeff d ∈ A ∧ ∀ s ∈ Ine (F := ℚ) A, s (Q.coeff d) = Q.coeff d) ∧ Q.eval ζ = u := by sorry
