-- Prove2me | Theorems.hex_ee.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_efac_ne_zero_ff62af77993c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_efac_ne_zero_ff62af77993c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:08:53.989263+00:00
-- url     : https://prove2.me/theorems/ee807341-c353-5212-bb46-9d3acfa41b51
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations efac ne zero ff62af77993c: P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations efac ne zero ff62af77993c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations efac ne zero ff62af77993c construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations efac ne zero ff62af77993c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L43-L49

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaMeromorphicFromTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.TwoRelations
open Filter Topology

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_efac_ne_zero_ff62af77993c {l h : ℕ} (hl : l.Prime) (hh : h ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    efac l h s ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«TwoRelations».«efac_ne_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_efac_ne_zero_ff62af77993c
