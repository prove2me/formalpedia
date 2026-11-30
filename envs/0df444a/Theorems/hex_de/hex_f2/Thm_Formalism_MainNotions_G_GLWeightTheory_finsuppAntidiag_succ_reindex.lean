-- Prove2me | Theorems.hex_de.hex_f2.Thm_Formalism_MainNotions_G_GLWeightTheory_finsuppAntidiag_succ_reindex
-- name    : Formalism.MainNotions.G.GLWeightTheory.finsuppAntidiag_succ_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:42:49.428872+00:00
-- url     : https://prove2.me/theorems/def230bc-7cd4-4cd0-a3ce-e3b28d0f01ae
-- title:
--   GLWeight Theory: finsupp Antidiag succ reindex
-- statement:
--   The GLWeight Theory construction uses the finsupp Antidiag succ reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerSumSucc.lean#L75-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolarizationDividedPowerSumSucc.lean#L75-L125

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_23.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerSumSucc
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
variable {R : Type*} [CommRing R] {σ ι : Type*} [DecidableEq ι]

theorem Formalism.MainNotions.G.GLWeightTheory.finsuppAntidiag_succ_reindex {N : Type*} [AddCommMonoid N] (s : Finset ι) (k : ℕ) (l : ι) (hl : l ∈ s)
    (F : (ι →₀ ℕ) → N) :
    ∑ g ∈ Finset.finsuppAntidiag s (k + 1), (g l) • F g =
      ∑ f ∈ Finset.finsuppAntidiag s k, (f l + 1) • F (f + Finsupp.single l 1) := by sorry
