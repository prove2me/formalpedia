-- Prove2me | Theorems.hex_f6.hex_9e.Thm_GlobalTheory_LeviCut_GridScalarProof_van_Ico_of_range
-- name    : GlobalTheory.LeviCut.GridScalarProof.van_Ico_of_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:36:04.805987+00:00
-- url     : https://prove2.me/theorems/f69e9761-ea6e-5b22-844d-a1d55ca03560
-- title:
--   Grid Scalar Proof: van Ico of range
-- statement:
--   The Grid Scalar Proof construction uses the van Ico of range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L155-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L155-L165

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem GlobalTheory.LeviCut.GridScalarProof.van_Ico_of_range {a b : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} (hD : Dom (a + b) e lam)
    {T : Module.End ℚ V} (hT : T ∈ vanSub (a + b) e lam (Finset.range a)) {i : ℕ} (hi : i ≤ a) :
    T ∈ vanSub (a + b) e lam (Finset.Ico i a) := by sorry
