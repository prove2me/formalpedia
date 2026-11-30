-- Prove2me | Theorems.hex_e3.hex_1d.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_dyadic_count
-- name    : Formalism.MainNotions.N.CuspidalLatticeIdempotents.dyadic_count
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:13:03.212428+00:00
-- url     : https://prove2.me/theorems/e31d6f11-8c22-5f21-9e4d-c896d186cbac
-- title:
--   Cuspidal Lattice Idempotents: dyadic count
-- statement:
--   The Cuspidal Lattice Idempotents construction uses the dyadic count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PrimesEffectiveChebotarev.lean#L102-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PrimesEffectiveChebotarev.lean#L102-L123

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_01.hex_3f.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropositionOneCentralCount
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_19.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesOverLiterature_RayPrimeCountAllToSquarefree
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CuspidalLatticeIdempotents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open scoped ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.CuspidalLatticeIdempotents.dyadic_count (P : ℕ → Prop) [DecidablePred P] (X : ℝ) (J : ℕ) :
    ((Finset.range (⌊X⌋₊ + 1)).filter (fun p => P p ∧ (p : ℝ) ≤ X)).card ≤
      ((Finset.range (⌊X⌋₊ + 1)).filter (fun p => P p ∧ (p : ℝ) ≤ X / 2 ^ J)).card +
      ∑ j ∈ Finset.range J, ((Finset.range (⌊X⌋₊ + 1)).filter
        (fun p => P p ∧ X / 2 ^ (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * (X / 2 ^ (j + 1)))).card := by sorry
