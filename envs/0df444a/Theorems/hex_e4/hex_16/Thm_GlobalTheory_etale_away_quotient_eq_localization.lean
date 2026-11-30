-- Prove2me | Theorems.hex_e4.hex_16.Thm_GlobalTheory_etale_away_quotient_eq_localization
-- name    : GlobalTheory.etale_away_quotient_eq_localization
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:32:59.958989+00:00
-- url     : https://prove2.me/theorems/e41651ba-6025-4416-85c1-5900da35c28f
-- title:
--   Global Theory: etale away quotient eq localization
-- statement:
--   The Global Theory construction uses the etale away quotient eq localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAwayQuotientEqLocalization.lean#L12-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAwayQuotientEqLocalization.lean#L12-L125

import Mathlib
import Definitions.hex_b7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolateMaximalAmongPrimesContainingEtaleStatement
import Definitions.hex_7c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalizationMembership
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleUniquePrimeLeMapMaximalStatement
import Definitions.hex_af.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentApproximationSurjective
import Definitions.hex_0f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DedekindPowerLocalization
import Definitions.hex_8f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationResidueApproximation
import Definitions.hex_6e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationInverseModF
import Definitions.hex_2a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayQuotientEqLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.etale_away_quotient_eq_localization :
    ∀ (B D : Type) [CommRing B] [IsDedekindDomain B] [CommRing D] [Algebra B D] [Algebra.Etale B D]
      (f : B), f ≠ 0 → ∀ (P : Ideal B), P.IsMaximal → f ∈ P → ∀ (Q : Ideal D), Q.IsPrime →
      Q.comap (algebraMap B D) = P → (∀ d : D, ∃ b : B, d - algebraMap B D b ∈ Q) →
      ∃ g : D, (∀ a : Localization.Away g, ∃ b : B,
          a - algebraMap B (Localization.Away g) b ∈
            Ideal.span {algebraMap B (Localization.Away g) f}) ∧
        ∀ b : B, algebraMap B (Localization.Away g) b ∈
            Ideal.span {algebraMap B (Localization.Away g) f} ↔
          ∃ s : B, s ∉ P ∧ s * b ∈ Ideal.span {f} := by sorry
