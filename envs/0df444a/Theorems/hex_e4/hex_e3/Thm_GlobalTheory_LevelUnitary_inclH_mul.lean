-- Prove2me | Theorems.hex_e4.hex_e3.Thm_GlobalTheory_LevelUnitary_inclH_mul
-- name    : GlobalTheory.LevelUnitary.inclH_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T02:48:27.412716+00:00
-- url     : https://prove2.me/theorems/e4e3d4bf-58a2-45c6-acf6-3705f081eb0f
-- title:
--   Level Unitary: incl H mul
-- statement:
--   The Level Unitary construction uses the incl H mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GramRight.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GramRight.lean#L22-L24

import Mathlib
import Definitions.hex_5d.hex_38.Def_Formalism_FormalDegreeBessel_StatementRP
import Definitions.hex_f1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GramRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open GlobalTheory GlobalTheory.LevelUnitary
variable (k i r' : ℕ)

theorem GlobalTheory.LevelUnitary.inclH_mul {m : Type} (M : Matrix (Fin (2 * (i + r') + k + 1)) m ℂ) (p : m) (j) :
    ((incl k i r')ᴴ * M) j p = M (levPos k i r' j) p := by sorry
