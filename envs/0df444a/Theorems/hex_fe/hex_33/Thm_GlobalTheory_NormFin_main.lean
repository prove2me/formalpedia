-- Prove2me | Theorems.hex_fe.hex_33.Thm_GlobalTheory_NormFin_main
-- name    : GlobalTheory.NormFin.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:22:41.773123+00:00
-- url     : https://prove2.me/theorems/fe3318df-7fd6-51d8-adce-326363bd2cce
-- title:
--   Norm Fin: main
-- statement:
--   The Norm Fin construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisationDvrTensorSeparableFinite.lean#L10-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisationDvrTensorSeparableFinite.lean#L10-L64

import Mathlib
import Definitions.hex_a3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIntegralClosureOfFormallyUnramified
import Definitions.hex_fe.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationDvrTensorSeparableFinite
import Theorems.hex_cc.hex_ac.Thm_GlobalTheory_AbhFin_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.NormFin

theorem GlobalTheory.NormFin.main : ∀ (S K L D : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra S D] [Module.Finite S D] [FaithfulSMul S D],
    Module.Finite D (integralClosure D (TensorProduct S D L)) := by sorry
