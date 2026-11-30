-- Prove2me | Theorems.hex_fa.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Tw_ptsIntegral_conjLine
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.ptsIntegral_conjLine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:05:44.118345+00:00
-- url     : https://prove2.me/theorems/fa75e846-3ff9-488c-a033-955631393d41
-- title:
--   Tw: pts Integral conj Line
-- statement:
--   The Tw construction uses the pts Integral conj Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PtsIntegralConjLineEq.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PtsIntegralConjLineEq.lean#L10-L14

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_80.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArIntConj
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_31.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralConjLineEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory GlobalTheory.CompanionTheory.Ar.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw

theorem GlobalTheory.CompanionTheory.Ar.Tw.ptsIntegral_conjLine : PtsIndepStatement → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Q : Ideal (MRing ι)) (e : ℕ) (L : Fin e → HermLine ι) (A : HermLine ι) (s : MRing ι), IsArithVar Q (e + 1) → (∀ j, IsSmoothHerm (L j)) → IsSmoothHerm A → IsSectionOn Q A s → ptsIntegral Q (pot fun j => conjLine (L j)) (logNorm (conjLine A) s) = ptsIntegral Q (pot L) (logNorm A s) := by sorry
