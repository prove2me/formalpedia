-- Prove2me | Theorems.hex_e8.hex_9a.Thm_GlobalTheory_GaussCount_card_codim
-- name    : GlobalTheory.GaussCount.card_codim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:42:43.364583+00:00
-- url     : https://prove2.me/theorems/e89af9ac-e5b2-4e36-9c14-ede223e805ae
-- title:
--   Gauss Count: card codim
-- statement:
--   The Gauss Count construction uses the card codim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussBinomMulProd.lean#L135-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussBinomMulProd.lean#L135-L150

import Mathlib
import Definitions.hex_8d.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialFormula
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussBinomMulProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula
open GlobalTheory GlobalTheory.GaussCount
open Module

theorem GlobalTheory.GaussCount.card_codim (k : Type) [Field k] [Finite k] (V : Type) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (j : ℕ) :
    Nat.card {L : Submodule k V // finrank k (V ⧸ L) = j} =
      _root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom (Nat.card k) (finrank k V) j := by sorry
