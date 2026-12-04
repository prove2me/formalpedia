-- Prove2me | Theorems.hex_fa.hex_49.Thm_GlobalTheory_RowReal_pairwise_flatMap_band
-- name    : GlobalTheory.RowReal.pairwise_flatMap_band
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:02:33.338552+00:00
-- url     : https://prove2.me/theorems/fa4966be-d496-5072-ad4a-ce43e41c7481
-- title:
--   Row Real: pairwise flat Map band
-- statement:
--   The Row Real construction uses the pairwise flat Map band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairwiseFlatMapBand.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairwiseFlatMapBand.lean#L25-L30

import Mathlib
import Definitions.hex_35.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ToPairMul
import Definitions.hex_a3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairwiseFlatMapBand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open GlobalTheory GlobalTheory.RowReal

theorem GlobalTheory.RowReal.pairwise_flatMap_band {n : ℕ} (f : Fin n → List ℚ) (lo hi : Fin n → ℚ)
    (hp : ∀ i, (f i).Pairwise (· > ·)) (hb : ∀ i, ∀ x ∈ f i, lo i ≤ x ∧ x ≤ hi i)
    (hs : ∀ i j : Fin n, i < j → hi j < lo i) : ((List.finRange n).flatMap f).Pairwise (· > ·) := by sorry
