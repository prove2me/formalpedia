-- Prove2me | Theorems.hex_ee.hex_57.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_sizeE_add_smul_d35d4cbef6ed
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_sizeE_add_smul_d35d4cbef6ed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:34.736795+00:00
-- url     : https://prove2.me/theorems/ee570708-e7cd-5ca4-afc5-942783ffa32e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay size E add smul d35d4cbef6ed: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay size E add smul d35d4cbe
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay size E add smul d35d4cbef6ed construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay size E add smul d35d4cbef6ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniValuesNegativeIntegersRational.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniValuesNegativeIntegersRational.lean#L34-L37

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_0b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDerivativeGrowthBoundStatement
import Definitions.hex_c3.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesRealDerivativeFormulaStatement
import Definitions.hex_cd.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniValuesNegativeIntegersRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.DiffDecay

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_sizeE_add_smul_d35d4cbef6ed {r : ℕ} (x : Fin r → ℝ) (c : Fin r) (τ : ℝ) :
    sizeE (x + τ • (Pi.single c 1 : Fin r → ℝ)) = sizeE x + τ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DiffDecay».«sizeE_add_smul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_sizeE_add_smul_d35d4cbef6ed
