-- Prove2me | Theorems.hex_eb.hex_07.Thm_UpperTheory_finite_level_of_finite_level_mod
-- name    : UpperTheory.finite_level_of_finite_level_mod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:27.065654+00:00
-- url     : https://prove2.me/theorems/eb077bf5-b303-5394-8977-9b9941c4d4e5
-- title:
--   Upper Theory: finite level of finite level mod
-- statement:
--   The Upper Theory construction uses the finite level of finite level mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FiniteLevelOfFiniteLevelMod.lean#L50-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FiniteLevelOfFiniteLevelMod.lean#L50-L85

import Definitions.hex_7d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateDefs
import Definitions.hex_a6.hex_42.Def_ReciprocityTheory_GroupCohomology_ImportsAlt
import Definitions.hex_90.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_NonemptyCohomologyRestrictScalarsLinearEquiv
import Definitions.hex_cf.hex_3f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_CardCokernelTransposeEqCardKernel
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_ZModInj
import Definitions.hex_75.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Killed
import Definitions.hex_b4.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteLevelOfFiniteLevelMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology

theorem UpperTheory.finite_level_of_finite_level_mod :
    ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] (χ : G →* ℤ_[l]ˣ) (d : ℕ), FinLevelMod l G χ d → FinLevel l G χ d := by sorry
