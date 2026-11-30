-- Prove2me | Theorems.hex_eb.hex_93.Thm_Formalism_MainNotions_G_ColumnFamilies_binomialPol_mem_dominatedWeightPolynomials
-- name    : Formalism.MainNotions.G.ColumnFamilies.binomialPol_mem_dominatedWeightPolynomials
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:28:10.637698+00:00
-- url     : https://prove2.me/theorems/eb9395f7-5418-5e54-a46f-5bfd6b011903
-- title:
--   Column Families: binomial Pol mem dominated Weight Polynomials
-- statement:
--   The Column Families construction uses the binomial Pol mem dominated Weight Polynomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/TorusComponentMemDominatedWeightPolynomials.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/TorusComponentMemDominatedWeightPolynomials.lean#L122-L135

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_3c.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_TorusComponentMemDominatedWeightPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
  (Pr : (Fin n → ℤ) → Prop)

theorem Formalism.MainNotions.G.ColumnFamilies.binomialPol_mem_dominatedWeightPolynomials (hTo : TorusActsThroughWeight) (a : Fin n) (k : ℕ) (y : MvPolynomial (ι × Fin n) R)
    (hy : y ∈ dominatedWeightPolynomials LL S Pr) : binomPol R LL S a k y ∈ dominatedWeightPolynomials LL S Pr := by sorry
