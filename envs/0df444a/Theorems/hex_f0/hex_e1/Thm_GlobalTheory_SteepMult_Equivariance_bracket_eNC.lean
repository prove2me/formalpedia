-- Prove2me | Theorems.hex_f0.hex_e1.Thm_GlobalTheory_SteepMult_Equivariance_bracket_eNC
-- name    : GlobalTheory.SteepMult.Equivariance.bracket_eNC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:19:51.943565+00:00
-- url     : https://prove2.me/theorems/f0e13fa5-adf2-5472-afbf-631d7ced6fdb
-- title:
--   Equivariance: bracket e NC
-- statement:
--   The Equivariance construction uses the bracket e NC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationMapEquivariant.lean#L32-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationMapEquivariant.lean#L32-L77

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationMapEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Equivariance
variable {R S : ℕ}

theorem GlobalTheory.SteepMult.Equivariance.bracket_eNC {Z : Mat R S} (hZ : IsKC Z) (x : NC R S) :
    Z * eNC x - eNC x * Z = ∑ y, adP Z y x • eNC y := by sorry
