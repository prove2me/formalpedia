-- Prove2me | Theorems.hex_de.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_evalSub_range
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.evalSub_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:44:09.556404+00:00
-- url     : https://prove2.me/theorems/de011471-ed16-4af4-95f1-218a17ad061b
-- title:
--   Cell: eval Sub range
-- statement:
--   The Cell construction uses the eval Sub range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationClosureSmooth.lean#L39-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationClosureSmooth.lean#L39-L58

import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.evalSub_range {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {ι : Type} (R : Subring Ω)
    (v : ι → K) : (evalSub R v).range =
      Subring.closure (((R.map (algebraMap Ω K) : Subring K) : Set K) ∪ Set.range v) := by sorry
