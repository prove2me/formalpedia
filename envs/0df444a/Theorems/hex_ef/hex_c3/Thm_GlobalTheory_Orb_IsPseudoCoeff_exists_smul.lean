-- Prove2me | Theorems.hex_ef.hex_c3.Thm_GlobalTheory_Orb_IsPseudoCoeff_exists_smul
-- name    : GlobalTheory.Orb.IsPseudoCoeff.exists_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:13:29.495505+00:00
-- url     : https://prove2.me/theorems/efc3c7eb-c72d-5dc9-9977-0ffe8396b381
-- title:
--   Is Pseudo Coeff: exists smul
-- statement:
--   The Is Pseudo Coeff construction uses the exists smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L242-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L242-L247

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Theorems.hex_c1.hex_6d.Thm_GlobalTheory_AdelicU_IsRestrGroup_exists_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H n V W : Type} [Group H] [TopologicalSpace H] [Fintype n] [DecidableEq n] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [MeasurableSpace H]
  {ι : H →* Matrix n n ℂ} {μ : Measure H} {c : ℝ≥0}
variable [CompleteSpace V] [CompleteSpace W]
variable [BorelSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H]
  [μ.IsHaarMeasure]

theorem GlobalTheory.Orb.IsPseudoCoeff.exists_smul {D : H →* (V →L[ℂ] V)} {f : H → ℂ} (h : IsPseudoCoeff ι μ D f) (ν : Measure H)
    [ν.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ IsPseudoCoeff ι ν D ((c : ℂ)⁻¹ • f) := by sorry
