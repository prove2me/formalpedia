-- Prove2me | Theorems.hex_f2.hex_49.Thm_GlobalTheory_LowDet_multilinear_add_smul
-- name    : GlobalTheory.LowDet.multilinear_add_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:19.862674+00:00
-- url     : https://prove2.me/theorems/f249e298-8537-5e35-b9a8-62a43c809b01
-- title:
--   Low Det: multilinear add smul
-- statement:
--   The Low Det construction uses the multilinear add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L49-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetNeZeroOfLowestFormNeZeroPresentation.lean#L49-L80

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_75.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetNeZeroOfLowestFormNeZeroPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.NewPrime
open GlobalTheory GlobalTheory.LowDet
variable {R m n : Type} [CommRing R]

theorem GlobalTheory.LowDet.multilinear_add_smul [Fintype m] [DecidableEq m] (f : MultilinearMap R (fun _ : m => n → R) R)
    (M V : m → n → R) (x : R) (hx : x * x = 0) :
    f (M + x • V) = f M + x * ∑ i, f (Function.update M i (V i)) := by sorry
