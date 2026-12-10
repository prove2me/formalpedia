-- Prove2me | Theorems.hex_fb.hex_be.Thm_GlobalTheory_TotTwoBaseChange_piSL_bijective
-- name    : GlobalTheory.TotTwoBaseChange.piSL_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:20:14.331639+00:00
-- url     : https://prove2.me/theorems/fbbee5b6-63f2-532e-8a0e-0c85ec0d3812
-- title:
--   Tot Two Base Change: pi SL bijective
-- statement:
--   The Tot Two Base Change construction uses the pi SL bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalTwoCochainsFiniteCategoryBaseChangeBijectiv.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalTwoCochainsFiniteCategoryBaseChangeBijectiv.lean#L25-L27

import Mathlib
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_33.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSemiPiBijective
import Definitions.hex_ca.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftBaseChangeProdBijectiveSemilinear
import Definitions.hex_0b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLiftSemiOfSemilinearHom
import Definitions.hex_84.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLiftSemiMOm
import Definitions.hex_ce.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalTwoCochainsFiniteCategoryBaseChangeBijectiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TotTwoBaseChange
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {J : Type} {M M' : J → Type}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, AddCommGroup (M' i)] [∀ i, Module R' (M' i)]

theorem GlobalTheory.TotTwoBaseChange.piSL_bijective [Finite J] {f : ∀ i, M i →ₛₗ[algebraMap R R'] M' i}
    (hf : ∀ i, Function.Bijective (liftSemi (f i))) : Function.Bijective (liftSemi (piSL f)) := by sorry
