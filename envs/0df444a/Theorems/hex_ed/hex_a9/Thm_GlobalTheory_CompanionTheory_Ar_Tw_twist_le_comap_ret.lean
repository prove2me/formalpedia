-- Prove2me | Theorems.hex_ed.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Tw_twist_le_comap_ret
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.twist_le_comap_ret
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:33:09.724988+00:00
-- url     : https://prove2.me/theorems/eda9f007-23ad-4b29-b4ce-a701e58c3b7c
-- title:
--   Tw: twist le comap ret
-- statement:
--   The Tw construction uses the twist le comap ret property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean#L54-L59

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Tw.twist_le_comap_ret (p : ℕ) (W : Ideal (MRing ι)) : twist p W ≤ W.comap ret := by sorry
