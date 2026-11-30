-- Prove2me | Theorems.hex_ef.hex_20.Thm_GlobalTheory_GamMul_UnipPlaced_superDiag_mul_unip
-- name    : GlobalTheory.GamMul.UnipPlaced.superDiag_mul_unip
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:38:32.191237+00:00
-- url     : https://prove2.me/theorems/ef20c97e-0bb2-5e10-b82d-a85aa956fefd
-- title:
--   Unip Placed: super Diag mul unip
-- statement:
--   The Unip Placed construction uses the super Diag mul unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentMemUpperUnipotent.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockUnipotentMemUpperUnipotent.lean#L31-L35

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_5a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentMemUpperUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.UnipPlaced
variable {R : Type} [CommRing R]

theorem GlobalTheory.GamMul.UnipPlaced.superDiag_mul_unip {n : ℕ} {u v : GL (Fin n) R} (hu : u ∈ unipB R (Fin n)) (hv : v ∈ unipB R (Fin n)) :
    superDiag (u * v) = superDiag u + superDiag v := by sorry
