-- Prove2me | Theorems.hex_e7.hex_ea.Thm_GlobalTheory_TorFin_TorusExp_dot_swap
-- name    : GlobalTheory.TorFin.TorusExp.dot_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:14:04.299765+00:00
-- url     : https://prove2.me/theorems/e7eaae78-e661-54c4-bf87-45ad30fc9ff0
-- title:
--   Torus Exp: dot swap
-- statement:
--   The Torus Exp construction uses the dot swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExponentialProjection.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExponentialProjection.lean#L12-L14

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExponentialProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.TorusExp
variable {n : ℕ}

theorem GlobalTheory.TorFin.TorusExp.dot_swap {J : Matrix (Fin n) (Fin n) ℂ} (hJ : Jᴴ = J) (u v : Fin n → ℂ) :
    (star u ᵥ* J) ⬝ᵥ v = star ((star v ᵥ* J) ⬝ᵥ u) := by sorry
