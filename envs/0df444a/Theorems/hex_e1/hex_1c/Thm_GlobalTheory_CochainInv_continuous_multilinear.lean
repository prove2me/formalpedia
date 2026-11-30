-- Prove2me | Theorems.hex_e1.hex_1c.Thm_GlobalTheory_CochainInv_continuous_multilinear
-- name    : GlobalTheory.CochainInv.continuous_multilinear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:36:35.675952+00:00
-- url     : https://prove2.me/theorems/e11ce0c9-b35a-59b0-8965-b039a45f9d2b
-- title:
--   Cochain Inv: continuous multilinear
-- statement:
--   The Cochain Inv construction uses the continuous multilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDerivativeSeparatingDual.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDerivativeSeparatingDual.lean#L12-L26

import Mathlib
import Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_cf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactDerivativeSeparatingDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CochainInv

theorem GlobalTheory.CochainInv.continuous_multilinear {ι : Type} [Fintype ι] {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : MultilinearMap ℝ (fun _ : ι => V) G) :
    Continuous f := by sorry
