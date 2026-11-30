-- Prove2me | Theorems.hex_df.hex_2f.Thm_GlobalTheory_ExtFunctor_wedgeVec_self
-- name    : GlobalTheory.ExtFunctor.wedgeVec_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:29:28.500411+00:00
-- url     : https://prove2.me/theorems/df2f686f-dc03-5937-8f74-698d33202fea
-- title:
--   Ext Functor: wedge Vec self
-- statement:
--   The Ext Functor construction uses the wedge Vec self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L70-L75

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}

theorem GlobalTheory.ExtFunctor.wedgeVec_self (v : Fin m → ℂ) (w : Ext m) : wedgeVec v (wedgeVec v w) = 0 := by sorry
