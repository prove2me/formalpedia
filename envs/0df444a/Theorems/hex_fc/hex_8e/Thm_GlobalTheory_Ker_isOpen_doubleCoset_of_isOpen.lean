-- Prove2me | Theorems.hex_fc.hex_8e.Thm_GlobalTheory_Ker_isOpen_doubleCoset_of_isOpen
-- name    : GlobalTheory.Ker.isOpen_doubleCoset_of_isOpen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:43:13.38006+00:00
-- url     : https://prove2.me/theorems/fc8e6bef-b7c9-50bf-8525-4b7862b60378
-- title:
--   Ker: is Open double Coset of is Open
-- statement:
--   The Ker construction uses the is Open double Coset of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IntegralFundamentalDomainEqSumDoubleCoset.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IntegralFundamentalDomainEqSumDoubleCoset.lean#L19-L31

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegralFundamentalDomainEqSumDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.Ker
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Matrix Complex NumberField MeasureTheory
open scoped ComplexConjugate ComplexOrder Real Classical
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.Ker.isOpen_doubleCoset_of_isOpen (Γ K : Subgroup G) (hK : IsOpen (K : Set G)) (a : G) :
    IsOpen {x : G | ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * a * k} := by sorry
