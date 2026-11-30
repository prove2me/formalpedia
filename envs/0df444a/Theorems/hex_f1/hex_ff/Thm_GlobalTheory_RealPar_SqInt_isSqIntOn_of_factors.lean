-- Prove2me | Theorems.hex_f1.hex_ff.Thm_GlobalTheory_RealPar_SqInt_isSqIntOn_of_factors
-- name    : GlobalTheory.RealPar.SqInt.isSqIntOn_of_factors
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:31:19.781634+00:00
-- url     : https://prove2.me/theorems/f1ffbda5-b329-5b53-a2e7-77a1799f660e
-- title:
--   Sq Int: is Sq Int On of factors
-- statement:
--   The Sq Int construction uses the is Sq Int On of factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/BlockOrderedSquareIntegrable.lean#L102-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/BlockOrderedSquareIntegrable.lean#L102-L116

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.SqInt
variable {p q n : ℕ}

theorem GlobalTheory.RealPar.SqInt.isSqIntOn_of_factors : ∀ (p q n : ℕ) (e : Ix p q ≃ Fin n) (ε : Fin n → Bool) (T : GrpData p q) (R : DSRep T)
    (σ : Matrix (Fin n) (Fin n) ℂ → (R.U.H →L[ℂ] R.U.H)), BlockOrd e ε → Factors R.U e σ → IsSqIntOn ε σ := by sorry
