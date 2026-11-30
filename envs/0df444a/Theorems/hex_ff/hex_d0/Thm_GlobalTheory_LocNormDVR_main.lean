-- Prove2me | Theorems.hex_ff.hex_d0.Thm_GlobalTheory_LocNormDVR_main
-- name    : GlobalTheory.LocNormDVR.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:43:37.546028+00:00
-- url     : https://prove2.me/theorems/ffd09529-a7a5-4476-8213-53c3086e4682
-- title:
--   Loc Norm DVR: main
-- statement:
--   The Loc Norm DVR construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationNormalizationRootAdjoinIsDVR.lean#L17-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationNormalizationRootAdjoinIsDVR.lean#L17-L118

import Mathlib
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapIntegralClosureTensorEq
import Definitions.hex_8c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationDvrTensorSeparableFiniteStatement
import Definitions.hex_3e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationIntegralClosureArtinianReducedDomainStatement
import Definitions.hex_a2.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerUniformiserAdjoinRootTensorIsReducedStatement
import Definitions.hex_5f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationNormalizationRootAdjoinIsDVR
import Theorems.hex_cc.hex_ac.Thm_GlobalTheory_AbhFin_main
import Theorems.hex_fe.hex_33.Thm_GlobalTheory_NormFin_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.LocNormDVR

theorem GlobalTheory.LocNormDVR.main : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (π : S) (e : ℕ) (D : Type) [CommRing D] [Algebra S D],
    Nonempty (D ≃ₐ[S] AdjoinRoot (Polynomial.X ^ e - Polynomial.C π)) → Irreducible π → IsUnit (e : S) →
    ∀ [IsDomain D] [IsDiscreteValuationRing D] (Q : Ideal (integralClosure D (TensorProduct S D L))) [Q.IsMaximal],
    ∃ _ : IsDomain (Localization.AtPrime Q), IsDiscreteValuationRing (Localization.AtPrime Q) := by sorry
