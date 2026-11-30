-- Prove2me | Theorems.hex_e2.hex_2a.Thm_GlobalTheory_CompanionTheory_RootsDivide_geom_isUnit
-- name    : GlobalTheory.CompanionTheory.RootsDivide.geom_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:26:03.452477+00:00
-- url     : https://prove2.me/theorems/e22a65c6-88f1-51e6-9f6f-bd0c5d7bc148
-- title:
--   Roots Divide: geom is Unit
-- statement:
--   The Roots Divide construction uses the geom is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatCastIsUnit.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatCastIsUnit.lean#L50-L64

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsDivide

theorem GlobalTheory.CompanionTheory.RootsDivide.geom_isUnit {B : Type} [CommRing B] (x : B) (hx : IsNilpotent (x - 1)) (n : ℕ)
    (hn : IsUnit (n : B)) : IsUnit (∑ i ∈ Finset.range n, x ^ i) := by sorry
