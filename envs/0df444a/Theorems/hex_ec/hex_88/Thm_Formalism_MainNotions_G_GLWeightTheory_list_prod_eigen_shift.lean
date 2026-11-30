-- Prove2me | Theorems.hex_ec.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_list_prod_eigen_shift
-- name    : Formalism.MainNotions.G.GLWeightTheory.list_prod_eigen_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:38:01.828259+00:00
-- url     : https://prove2.me/theorems/ec88006b-4d48-5c50-9101-2802627296c6
-- title:
--   GLWeight Theory: list prod eigen shift
-- statement:
--   The GLWeight Theory construction uses the list prod eigen shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralGeneratorsPreserveLattice.lean#L148-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralGeneratorsPreserveLattice.lean#L148-L160

import Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_dc.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralGeneratorsPreserveLattice
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
variable {K : Type} [Field K] [CharZero K] {σ : Type}

theorem Formalism.MainNotions.G.GLWeightTheory.list_prod_eigen_shift {V : Type*} [AddCommGroup V] [Module K V] (E : Module.End K V) (x : V) (w : K)
    (hx : E x = w • x) (k : ℕ) :
    ((List.range k).map fun j : ℕ => E - (j : K) • (1 : Module.End K V)).prod x =
      (∏ j ∈ Finset.range k, (w - (j : K))) • x := by sorry
