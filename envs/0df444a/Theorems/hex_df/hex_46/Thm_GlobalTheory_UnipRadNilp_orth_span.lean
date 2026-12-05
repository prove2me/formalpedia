-- Prove2me | Theorems.hex_df.hex_46.Thm_GlobalTheory_UnipRadNilp_orth_span
-- name    : GlobalTheory.UnipRadNilp.orth_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:20.592169+00:00
-- url     : https://prove2.me/theorems/df465188-ae7a-58db-a072-b88355ec13cd
-- title:
--   Unip Rad Nilp: orth span
-- statement:
--   The Unip Rad Nilp construction uses the orth span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlaceFlagUnipotentRadicalIsUnipotent.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlaceFlagUnipotentRadicalIsUnipotent.lean#L28-L37

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_6b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnipRadNilp
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n r : ℕ}

theorem GlobalTheory.UnipRadNilp.orth_span (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (b : ℕ) (w : Fin n → ℂ)
    (hw : ∀ c : Fin r, c.1 < b → hJ ε (e c) w = 0) : ∀ v ∈ spanLt e b, hJ ε v w = 0 := by sorry
