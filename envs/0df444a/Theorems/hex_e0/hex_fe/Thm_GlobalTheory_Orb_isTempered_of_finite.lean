-- Prove2me | Theorems.hex_e0.hex_fe.Thm_GlobalTheory_Orb_isTempered_of_finite
-- name    : GlobalTheory.Orb.isTempered_of_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:14:51.663362+00:00
-- url     : https://prove2.me/theorems/e0fe0d23-43c8-5e88-8276-0501ae2ce684
-- title:
--   Orb: is Tempered of finite
-- statement:
--   The Orb construction uses the is Tempered of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L248-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ContinuousOfMemCcSmooth.lean#L248-L253

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralIdempotentIrreducibleCharacterProps
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate ContDiff InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H n : Type} [Group H] [TopologicalSpace H] [Fintype n] [DecidableEq n]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable [MeasurableSpace H]
variable [CompleteSpace V] [CompleteSpace W]
variable {ι : H →* Matrix n n ℂ} {μ : Measure H} {π : H →* (V →L[ℂ] V)} [BorelSpace H]
omit [CompleteSpace V]

theorem GlobalTheory.Orb.isTempered_of_finite [IsFiniteMeasure μ] [SecondCountableTopology H] [Nontrivial V] (hπ : IsUnitaryRep π) :
    IsTempered μ π := by sorry
