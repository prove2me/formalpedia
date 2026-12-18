-- Prove2me | Theorems.hex_f5.hex_7b.Thm_GlobalTheory_ChainPts_SysB_root_assoc_step
-- name    : GlobalTheory.ChainPts.SysB.root_assoc_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:49:50.837066+00:00
-- url     : https://prove2.me/theorems/f57ba7ca-3257-5a51-814b-b9575e7a271c
-- title:
--   Sys B: root assoc step
-- statement:
--   The Sys B construction uses the root assoc step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean#L32-L49

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_f7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.CechPic
open GlobalTheory.GroupBplus (AffOp Kbar)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB
variable {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.ChainPts.SysB.root_assoc_step {j : ℕ} {ξ : R} (hz : IsPrimitiveRoot ξ (p ^ (j + 2))) :
    Associated ((ξ - 1) ^ p) (ξ ^ p - 1) := by sorry
