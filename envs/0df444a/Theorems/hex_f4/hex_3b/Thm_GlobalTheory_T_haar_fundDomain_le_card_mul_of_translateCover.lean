-- Prove2me | Theorems.hex_f4.hex_3b.Thm_GlobalTheory_T_haar_fundDomain_le_card_mul_of_translateCover
-- name    : GlobalTheory.T.haar_fundDomain_le_card_mul_of_translateCover
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T07:04:43.720611+00:00
-- url     : https://prove2.me/theorems/f43b6e57-afb0-5389-b9d9-a3ca527e95f3
-- title:
--   T: haar fund Domain le card mul of translate Cover
-- statement:
--   The T construction uses the haar fund Domain le card mul of translate Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarFundDomainLeCardMulOfTranslateCoverStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarFundDomainLeCardMulOfTranslateCoverStatement.lean#L11-L12

import Mathlib
import Definitions.hex_d2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundDomainLeCardMulOfTranslateCover
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundDomainLeCardMulOfTranslateCoverStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haar_fundDomain_le_card_mul_of_translateCover : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Λ : Subgroup G) [Countable Λ] (ν : Measure N) (DN : Set N) (b : G) (κ : ℝ≥0∞) (V : Set G) (Y : Finset G), ν.IsHaarMeasure → IsFundamentalDomain (Λ.subgroupOf N) DN ν → IsCompact V → (∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ u : N, f (b * u * b⁻¹) ∂ν = κ * ∫⁻ u : N, f u ∂ν) → (∀ y ∈ Y, y ∈ N) → (∀ u ∈ N, ∃ γ ∈ Λ, γ ∈ N ∧ ∃ y ∈ Y, ∃ w ∈ V, γ * u = y * b⁻¹ * w * b) → ν DN ≤ Y.card * (κ * ν {u | (u : G) ∈ V}) := by sorry
