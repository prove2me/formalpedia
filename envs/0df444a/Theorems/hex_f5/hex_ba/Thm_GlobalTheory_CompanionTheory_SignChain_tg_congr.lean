-- Prove2me | Theorems.hex_f5.hex_ba.Thm_GlobalTheory_CompanionTheory_SignChain_tg_congr
-- name    : GlobalTheory.CompanionTheory.SignChain.tg_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:19:44.14251+00:00
-- url     : https://prove2.me/theorems/f5ba040f-7201-5384-81a9-fdfd88ea12df
-- title:
--   Sign Chain: tg congr
-- statement:
--   The Sign Chain construction uses the tg congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L131-L138

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.SignChain.tg_congr (ε : SignType) (i : Fin m) {c c' : Finset (Fin m → SignType)}
    (h1 : (c.filter fun e => e i = -ε) = c'.filter fun e => e i = -ε)
    (h2 : ¬ (c.filter fun e => e i = -ε).Nonempty →
      (c.filter fun e => e i = 0) = c'.filter fun e => e i = 0) : tg ε i c = tg ε i c' := by sorry
