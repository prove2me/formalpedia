-- Prove2me | Theorems.hex_f5.hex_8a.Thm_GlobalTheory_MoveCompare_degNu_eq
-- name    : GlobalTheory.MoveCompare.degNu_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:28:02.650864+00:00
-- url     : https://prove2.me/theorems/f58ae38d-0a11-58b5-b897-a4d205e72d22
-- title:
--   Move Compare: deg Nu eq
-- statement:
--   The Move Compare construction uses the deg Nu eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StepBoxIffStepSuppDeg.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StepBoxIffStepSuppDeg.lean#L82-L92

import Mathlib
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_d4.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MovementLaw
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StepBoxIffStepSuppDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.MoveCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.MoveCompare.degNu_eq {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (u : Pr.Word) {i : ℕ} (hi : i < R.m) (τ : X.Tau) :
    IndexExponentDegree.degNu (W.lamTrue u i) (nuLast W u i) τ = ∑ k, (W.nuW u (i + 1) τ).w k := by sorry
