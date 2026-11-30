-- Prove2me | Theorems.hex_f2.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_v_det
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.Inhab.v_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:58:50.337267+00:00
-- url     : https://prove2.me/theorems/f26b5577-7951-4143-bc06-09105f83ccc6
-- title:
--   Inhab: v det
-- statement:
--   The Inhab construction uses the v det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L361-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L361-L375

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.CompanionTheory.Ar.Crv.Inhab.v_det {i : C.I} {n : ℕ}
    {b b' : Module.Basis (Fin n) K V} {L : AddSubgroup V} (h : IsLatOf C i b L)
    (h' : IsLatOf C i b' L) : C.v i (b.det b') = 1 := by sorry
