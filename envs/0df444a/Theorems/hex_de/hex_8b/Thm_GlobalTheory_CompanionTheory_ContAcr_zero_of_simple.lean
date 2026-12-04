-- Prove2me | Theorems.hex_de.hex_8b.Thm_GlobalTheory_CompanionTheory_ContAcr_zero_of_simple
-- name    : GlobalTheory.CompanionTheory.ContAcr.zero_of_simple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:55:44.278028+00:00
-- url     : https://prove2.me/theorems/de8b7555-50ff-5aa2-ae39-543a130f0df9
-- title:
--   Cont Acr: zero of simple
-- statement:
--   The Cont Acr construction uses the zero of simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean#L59-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean#L59-L84

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {R B X : Type} [CommRing R] [CommRing B] [TopologicalSpace X]
variable {j : B →+* R} {ev : X → R →+* B} {E : Clopens X → R}

theorem GlobalTheory.CompanionTheory.ContAcr.zero_of_simple [CompactSpace X] (hmul : ∀ V W, E (V ⊓ W) = E V * E W) (htop : E ⊤ = 1) (hbot : E ⊥ = 0)
    (hcompl : ∀ V, E V + E Vᶜ = 1) {x : R} (hx : Simple j ev E x) (h0 : ∀ z, ev z x = 0) : x = 0 := by sorry
