-- Prove2me | Theorems.hex_e0.hex_aa.Thm_GlobalTheory_OrbitsGLParab_mul_clr
-- name    : GlobalTheory.OrbitsGLParab.mul_clr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:01:49.673056+00:00
-- url     : https://prove2.me/theorems/e0aa519b-7aa6-56b3-8ca1-bd18e603b292
-- title:
--   Orbits GLParab: mul clr
-- statement:
--   The Orbits GLParab construction uses the mul clr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlParabolicOrbitRepresentatives.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlParabolicOrbitRepresentatives.lean#L47-L52

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlParabolicOrbitRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.OrbitsGLParab
variable {k : Type} [Field k]
variable {n m : ℕ}
open Classical

theorem GlobalTheory.OrbitsGLParab.mul_clr (X : Matrix (Fin n) (Fin m) k) (r : Fin n) (j : Fin m) :
    (X * clr X) r j = if cols X j ∈ Submodule.span k (cols X '' Set.Ioi j) then 0 else X r j := by sorry
