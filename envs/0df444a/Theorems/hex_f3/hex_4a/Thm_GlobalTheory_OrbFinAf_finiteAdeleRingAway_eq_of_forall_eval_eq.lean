-- Prove2me | Theorems.hex_f3.hex_4a.Thm_GlobalTheory_OrbFinAf_finiteAdeleRingAway_eq_of_forall_eval_eq
-- name    : GlobalTheory.OrbFinAf.finiteAdeleRingAway_eq_of_forall_eval_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:09:48.660337+00:00
-- url     : https://prove2.me/theorems/f34ab085-3ea1-5ec4-82a8-3dfff4cac774
-- title:
--   Orb Fin Af: finite Adele Ring Away eq of forall eval eq
-- statement:
--   The Orb Fin Af construction uses the finite Adele Ring Away eq of forall eval eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicPointExtOfComponents.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicPointExtOfComponents.lean#L10-L11

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_6a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPointExtOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf

theorem GlobalTheory.OrbFinAf.finiteAdeleRingAway_eq_of_forall_eval_eq {p : ℕ} {x y : AfP p} (h : ∀ v : AwayP p, AfP.eval v x = AfP.eval v y) : x = y := by sorry
