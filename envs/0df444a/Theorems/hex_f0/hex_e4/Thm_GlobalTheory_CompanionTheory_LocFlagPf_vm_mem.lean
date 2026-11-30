-- Prove2me | Theorems.hex_f0.hex_e4.Thm_GlobalTheory_CompanionTheory_LocFlagPf_vm_mem
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.vm_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:52:55.705399+00:00
-- url     : https://prove2.me/theorems/f0e4c81e-2077-5d4b-9402-95a51f108ee8
-- title:
--   Loc Flag Pf: vm mem
-- statement:
--   The Loc Flag Pf construction uses the vm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L71-L72

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocFlagPf.vm_mem (v : InfinitePlace E) {W : Submodule E (Fin n → E)} {x : Fin n → E} (hx : x ∈ W) :
    vm v.embedding x ∈ locSub v W := by sorry
