-- Prove2me | Theorems.hex_eb.hex_01.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_StellarLI_main_69150701f62f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_StellarLI_main_69150701f62f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:37:54.278914+00:00
-- url     : https://prove2.me/theorems/eb01e7d6-0d75-5497-95f1-34eff08c0c8d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Stellar LI main 69150701f62f: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Stellar LI main 69150701f62f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Stellar LI main 69150701f62f construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Stellar LI main 69150701f62f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComboNotMemSpan.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComboNotMemSpan.lean#L19-L51

import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_31.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComboNotMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones.StellarLI

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_StellarLI_main_69150701f62f : ∀ {V : Type} [AddCommGroup V] [Module ℚ V] [DecidableEq V] (p q : V) (r : Finset V) (a b : ℚ), 0 < a → 0 < b → p ≠ q → p ∉ r → q ∉ r →
  LinearIndepOn ℚ id ((insert p (insert q r) : Finset V) : Set V) →
  (a • p + b • q) ∉ r ∧ (a • p + b • q) ≠ p ∧ (a • p + b • q) ≠ q ∧
  LinearIndepOn ℚ id ((insert (a • p + b • q) (insert q r) : Finset V) : Set V) ∧
  LinearIndepOn ℚ id ((insert p (insert (a • p + b • q) r) : Finset V) : Set V) ∧
  LinearIndepOn ℚ id ((insert (a • p + b • q) r : Finset V) : Set V) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«StellarLI».«main» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_StellarLI_main_69150701f62f
