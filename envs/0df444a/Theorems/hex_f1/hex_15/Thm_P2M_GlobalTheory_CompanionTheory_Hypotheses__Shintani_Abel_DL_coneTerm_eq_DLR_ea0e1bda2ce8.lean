-- Prove2me | Theorems.hex_f1.hex_15.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_coneTerm_eq_DLR_ea0e1bda2ce8
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_coneTerm_eq_DLR_ea0e1bda2ce8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:11:03.98356+00:00
-- url     : https://prove2.me/theorems/f11559fd-7532-53e8-a813-9e4adba2d327
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL cone Term eq DLR ea0e1bda2ce8: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL cone Term eq DLR ea0e1bda2ce8
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL cone Term eq DLR ea0e1bda2ce8 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL cone Term eq DLR ea0e1bda2ce8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDifferenceConeTermEq.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDifferenceConeTermEq.lean#L23-L33

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_af.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDifferenceConeTermEq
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_coneTerm_eq_DLR_ea0e1bda2ce8 : ∀ (ι : Type) [Fintype ι] (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ) (s : ℂ) (cs : List (Fin r)) (m : Fin r → ℕ),
  DL cs (coneTerm a b s) m = DLR cs (Fr a b s 0) (fun i => (m i : ℝ)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DL_coneTerm_eq_DLR» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_coneTerm_eq_DLR_ea0e1bda2ce8
