-- Prove2me | Theorems.hex_df.hex_47.Thm_GlobalTheory_CurvSQ_orthProj_mul_covDel_orthLift
-- name    : GlobalTheory.CurvSQ.orthProj_mul_covDel_orthLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:57:31.687479+00:00
-- url     : https://prove2.me/theorems/df479d45-0b0e-5676-8ce5-cf333ae0cf8f
-- title:
--   Curv SQ: orth Proj mul cov Del orth Lift
-- statement:
--   The Curv SQ construction uses the orth Proj mul cov Del orth Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingTorsionPoints.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingTorsionPoints.lean#L60-L80

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CurvSubQuotTautPairGram
import Definitions.hex_a8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingTorsionPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.CurvSQ
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
variable {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ}

theorem GlobalTheory.CurvSQ.orthProj_mul_covDel_orthLift (h : IsHermFrame U H)
    (hs : ∀ z ∈ U, IsUnit (subGram (H z)).det) {x : V} (hx : x ∈ U) (ξ : V) :
    orthProj (H x) * (mdel (fun y => orthLift (H y)) x ξ + conn H x ξ * orthLift (H x)) = 0 := by sorry
