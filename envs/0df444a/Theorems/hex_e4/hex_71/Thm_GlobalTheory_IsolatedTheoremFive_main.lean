-- Prove2me | Theorems.hex_e4.hex_71.Thm_GlobalTheory_IsolatedTheoremFive_main
-- name    : GlobalTheory.IsolatedTheoremFive.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:40:23.02815+00:00
-- url     : https://prove2.me/theorems/e471dcf0-5c14-4f91-a89e-3ce19a569590
-- title:
--   Isolated Theorem Five: main
-- statement:
--   The Isolated Theorem Five construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImportsExtra.lean#L5-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImportsExtra.lean#L5-L19

import Mathlib
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IsolatedTheoremFive

theorem GlobalTheory.IsolatedTheoremFive.main {K K' : Type} [Field K] [Field K'] (φ : K →+* K') {n d : ℕ}
    (E : Matrix (Fin n) (Fin d) K) (h : Function.Injective (Matrix.mulVec E)) :
    Function.Injective (Matrix.mulVec (Matrix.map E (⇑φ : K → K'))) := by sorry
