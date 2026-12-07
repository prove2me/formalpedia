-- Prove2me | Theorems.hex_e1.hex_5d.Thm_GlobalTheory_FourierIsolation_tsum_indicator_eq_zero_of_mean
-- name    : GlobalTheory.FourierIsolation.tsum_indicator_eq_zero_of_mean
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:35:51.798566+00:00
-- url     : https://prove2.me/theorems/e15da395-5f90-5cdb-af4a-51739a26a5d8
-- title:
--   Fourier Isolation: tsum indicator eq zero of mean
-- statement:
--   The Fourier Isolation construction uses the tsum indicator eq zero of mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L97-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L97-L121

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishing
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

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
noncomputable section
open GlobalTheory GlobalTheory.FourierIsolation

theorem GlobalTheory.FourierIsolation.tsum_indicator_eq_zero_of_mean {ι : Type*} [Countable ι] (a : ι → ℂ) (ha : Summable a) (μ : ι → ℝ)
    (h : ∀ s : ℝ, ∑' i, a i * Complex.exp (-(2 * Real.pi * Complex.I) * ((s * μ i : ℝ) : ℂ)) = 0) :
    ∑' i, Set.indicator {i | μ i = 0} a i = 0 := by sorry
