-- Prove2me | Theorems.hex_e3.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_integral_formula_lattice_holds
-- name    : Formalism.MainNotions.G.GLWeightTheory.integral_formula_lattice_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:24:30.523398+00:00
-- url     : https://prove2.me/theorems/e3ca4c41-358d-501b-8f12-aa91be8b03c7
-- title:
--   GLWeight Theory: integral formula lattice holds
-- statement:
--   The GLWeight Theory construction uses the integral formula lattice holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralPolynomialsEnvelopingStable.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralPolynomialsEnvelopingStable.lean#L15-L20

import Definitions.hex_0f.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialIsotypicLatticeOfParts
import Definitions.hex_e7.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestWeightVectorFindim
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_b1.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MultidegreePartFinitelyGenerated
import Definitions.hex_dc.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralGeneratorsPreserveLattice
import Definitions.hex_03.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolynomialsEnvelopingStable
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

theorem Formalism.MainNotions.G.GLWeightTheory.integral_formula_lattice_holds : AdmissibleDVRIntegralFormLatticesStable := by sorry
