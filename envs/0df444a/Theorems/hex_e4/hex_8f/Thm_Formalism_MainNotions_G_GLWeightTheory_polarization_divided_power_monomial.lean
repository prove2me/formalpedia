-- Prove2me | Theorems.hex_e4.hex_8f.Thm_Formalism_MainNotions_G_GLWeightTheory_polarization_divided_power_monomial
-- name    : Formalism.MainNotions.G.GLWeightTheory.polarization_divided_power_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:56:29.251976+00:00
-- url     : https://prove2.me/theorems/e48fb87b-c7db-5851-a9c5-ab303429857e
-- title:
--   GLWeight Theory: polarization divided power monomial
-- statement:
--   The GLWeight Theory construction uses the polarization divided power monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerMonomial.lean#L48-L56

import Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DividedPowersPreserveZero
import Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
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
variable {K : Type} [Field K] {σ : Type}

theorem Formalism.MainNotions.G.GLWeightTheory.polarization_divided_power_monomial [CharZero K] (v w : σ) (hvw : v ≠ w) (k : ℕ) (m : σ →₀ ℕ) (c : K) :
    ((k.factorial : K)⁻¹) • (polarizationOperator K v w ^ k) (monomial m c) =
      monomial (m - Finsupp.single w k + Finsupp.single v k) (c * ((m w).choose k : K)) := by sorry
