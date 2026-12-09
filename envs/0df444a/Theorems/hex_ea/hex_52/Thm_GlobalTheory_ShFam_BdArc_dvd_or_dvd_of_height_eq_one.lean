-- Prove2me | Theorems.hex_ea.hex_52.Thm_GlobalTheory_ShFam_BdArc_dvd_or_dvd_of_height_eq_one
-- name    : GlobalTheory.ShFam.BdArc.dvd_or_dvd_of_height_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T17:45:29.35581+00:00
-- url     : https://prove2.me/theorems/ea52c88d-b627-5987-baf6-b203b84549d4
-- title:
--   Bd Arc: dvd or dvd of height eq one
-- statement:
--   The Bd Arc construction uses the dvd or dvd of height eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemRadicalOfHolomorphicRatioTendsto.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemRadicalOfHolomorphicRatioTendsto.lean#L32-L44

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_80.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicArcSmoothAlgebraNonvanishingStatement
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_48.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRadicalOfHolomorphicRatioTendsto
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.BdArc Filter Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.BdArc

theorem GlobalTheory.ShFam.BdArc.dvd_or_dvd_of_height_eq_one {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (P : Ideal A) [P.IsPrime] (hP : P.height = 1) (a b : A) :
    (∃ s, s ∉ P ∧ a ∣ s * b) ∨ ∃ s, s ∉ P ∧ b ∣ s * a := by sorry
