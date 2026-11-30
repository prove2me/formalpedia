-- Prove2me | Theorems.hex_fe.hex_09.Thm_Formalism_MainNotions_G_GLWeightTheory_divided_powers_preserve_letter
-- name    : Formalism.MainNotions.G.GLWeightTheory.divided_powers_preserve_letter
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:35:15.849611+00:00
-- url     : https://prove2.me/theorems/fe09c25d-dfdf-5c02-af4a-27f39afbdcef
-- title:
--   GLWeight Theory: divided powers preserve letter
-- statement:
--   The GLWeight Theory construction uses the divided powers preserve letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralGeneratorsPreserveLattice.lean#L213-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralGeneratorsPreserveLattice.lean#L213-L225

import Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_dc.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralGeneratorsPreserveLattice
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.G.GLWeightTheory.divided_powers_preserve_letter (p : ℕ) [Fact p.Prime] (Q : MvPolynomial (ι × Fin n) K → Prop) (hQ : MonomialGradedLattice p Q)
    (LL : Letters ι) (S : Set ι) (a b : Fin n) (hab : a ≠ b) (l : ι) : DividedPowersPreserve Q (letterPolarization K LL S a b l) := by sorry
