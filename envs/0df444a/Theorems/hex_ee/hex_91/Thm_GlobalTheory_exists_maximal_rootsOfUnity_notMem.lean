-- Prove2me | Theorems.hex_ee.hex_91.Thm_GlobalTheory_exists_maximal_rootsOfUnity_notMem
-- name    : GlobalTheory.exists_maximal_rootsOfUnity_notMem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:25:34.054809+00:00
-- url     : https://prove2.me/theorems/ee9159b4-0367-5a8a-8bd0-a2f33b7fc9c3
-- title:
--   Global Theory: exists maximal roots Of Unity not Mem
-- statement:
--   The Global Theory construction uses the exists maximal roots Of Unity not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherCoordinatesSInfRootsOfUnityEqBot.lean#L19-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherCoordinatesSInfRootsOfUnityEqBot.lean#L19-L52

import Mathlib
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherCoordinatesSInfRootsOfUnityEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_maximal_rootsOfUnity_notMem (F : Type) [Field F] [CharZero F] (d : ℕ)
    (a : MvPolynomial (Fin d) F) (ha : a ≠ 0) :
    ∃ P : Ideal (MvPolynomial (Fin d) F), P.IsMaximal ∧ a ∉ P ∧
      ∀ j, ∃ n : ℕ, 0 < n ∧ (MvPolynomial.X j : MvPolynomial (Fin d) F) ^ n - 1 ∈ P := by sorry
