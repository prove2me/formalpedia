-- Prove2me | Theorems.hex_e9.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Tw_isMultiHomogIdeal_twist
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.isMultiHomogIdeal_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:17:43.785692+00:00
-- url     : https://prove2.me/theorems/e9aab6cf-ed84-5d03-8da3-158790cb3f32
-- title:
--   Tw: is Multi Homog Ideal twist
-- statement:
--   The Tw construction uses the is Multi Homog Ideal twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsMultiHomogIdeal.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistIsMultiHomogIdeal.lean#L89-L99

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_c1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistIsMultiHomogIdeal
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

theorem GlobalTheory.CompanionTheory.Ar.Tw.isMultiHomogIdeal_twist (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (p : ℕ)
    (W : Ideal (MRing ι)) (hW : IsMultiHomogIdeal W) : IsMultiHomogIdeal (twist p W) := by sorry
