-- Prove2me | Theorems.hex_e4.hex_7c.Thm_DualFramesAlt_eigenRingInvariants_fiber_factor
-- name    : DualFramesAlt.eigenRingInvariants.fiber_factor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:22:57.797123+00:00
-- url     : https://prove2.me/theorems/e47c0f56-03c8-5775-a876-84c05c6e515c
-- title:
--   eigen Ring Invariants: fiber factor
-- statement:
--   The eigen Ring Invariants construction uses the fiber factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L617-L625
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L617-L625

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem DualFramesAlt.eigenRingInvariants.fiber_factor {s e : ℕ} (hes : e * s = l - 1) {r : O} (hr : r ∈ IsLocalRing.maximalIdeal O)
    (U : Finset O) (hU : ∀ t ∈ U, t ∈ IsLocalRing.maximalIdeal O)
    (hUr : ∀ t ∈ U, Ideal.Quotient.mk (Ia t) (toO (piP l s) - C r) = 0) (hcard : s ≤ U.card) :
    U.card = s ∧ ∃ k, IsUnit k ∧ toO (piP l s) - C r = (∏ t ∈ U, (X - C t)) * k := by sorry
