-- Prove2me | Theorems.hex_f6.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_conv_mem
-- name    : GlobalTheory.CompanionTheory.Ar.BT.CharExt.conv_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:31:00.690482+00:00
-- url     : https://prove2.me/theorems/f65dd163-52f9-4e2f-bd26-d4ec6748821a
-- title:
--   Char Ext: conv mem
-- statement:
--   The Char Ext construction uses the conv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharacters.lean#L34-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharacters.lean#L34-L63

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharExt
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] [Fintype T]
variable (K : Type) [Field K] [Algebra R K]
variable {K}

theorem GlobalTheory.CompanionTheory.Ar.BT.CharExt.conv_mem {A : Subalgebra R (T → R)} (hc : ∀ f ∈ A, (fun z : T × T => f (z.1 * z.2)) ∈ prodSpan A)
    {l m : T → K} (hl : l ∈ dualOrder K A) (hm : m ∈ dualOrder K A) : conv l m ∈ dualOrder K A := by sorry
