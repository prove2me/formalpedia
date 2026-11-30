-- Prove2me | Theorems.hex_f6.hex_ba.Thm_GlobalTheory_Shin_HcAssoc_par_parG
-- name    : GlobalTheory.Shin.HcAssoc.par_parG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:36:49.151435+00:00
-- url     : https://prove2.me/theorems/f6badebd-7f50-45f1-b515-07609b67e5df
-- title:
--   Hc Assoc: par par G
-- statement:
--   The Hc Assoc construction uses the par par G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L193-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L193-L207

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.HcAssoc.par_parG {a b c n : ℕ} (hn : n = a + b + c) (z : GL (Fin n) F) :
    (InPar (a + b) z ∧ InPar a (tlG (a + b) z)) ↔ (InPar a z ∧ InPar b (brG a (b + c) z)) := by sorry
