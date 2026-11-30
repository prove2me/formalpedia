-- Prove2me | Theorems.hex_f9.hex_0e.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_inert_iff_mem_zpowers
-- name    : Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.inert_iff_mem_zpowers
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:50:28.71113+00:00
-- url     : https://prove2.me/theorems/f90ecec5-c247-5d01-95f2-21d059a95aab
-- title:
--   Slope Test Remaining Choices: inert iff mem zpowers
-- statement:
--   The Slope Test Remaining Choices construction uses the inert iff mem zpowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PointsPropertyOfD7.lean#L111-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/PointsPropertyOfD7.lean#L111-L197

import Mathlib
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices

theorem Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.inert_iff_mem_zpowers (D : D7) (p : ℕ) (hp : p.Prime)
    (hram : (span {(p : ℤ)}).ramificationIdxIn (𝓞 D.host.E) = 1)
    (𝔭 : Ideal (𝓞 D.host.F)) (h𝔭 : 𝔭.IsPrime) (hlies : 𝔭.LiesOver (span {(p : ℤ)})) :
    Inert D 𝔭 ↔ D.R.cc ∈ Subgroup.zpowers (frob D p) := by sorry
