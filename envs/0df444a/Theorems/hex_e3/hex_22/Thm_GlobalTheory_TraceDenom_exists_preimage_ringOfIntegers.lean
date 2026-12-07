-- Prove2me | Theorems.hex_e3.hex_22.Thm_GlobalTheory_TraceDenom_exists_preimage_ringOfIntegers
-- name    : GlobalTheory.TraceDenom.exists_preimage_ringOfIntegers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:01:29.124016+00:00
-- url     : https://prove2.me/theorems/e32233ad-7aca-59a4-9626-39e57ca28b2e
-- title:
--   Trace Denom: exists preimage ring Of Integers
-- statement:
--   The Trace Denom construction uses the exists preimage ring Of Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDualLatticeDenominator.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDualLatticeDenominator.lean#L39-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominator
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDualLatticeDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TraceDenom

theorem GlobalTheory.TraceDenom.exists_preimage_ringOfIntegers {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (b : 𝓞 E) : ∃ a : 𝓞 E, σ (a : E) = b := by sorry
