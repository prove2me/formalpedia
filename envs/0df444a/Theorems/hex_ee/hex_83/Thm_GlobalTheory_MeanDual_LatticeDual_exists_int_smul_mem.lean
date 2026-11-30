-- Prove2me | Theorems.hex_ee.hex_83.Thm_GlobalTheory_MeanDual_LatticeDual_exists_int_smul_mem
-- name    : GlobalTheory.MeanDual.LatticeDual.exists_int_smul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:45:10.973253+00:00
-- url     : https://prove2.me/theorems/ee8314f8-5a2a-5411-9e5c-a5b02c388f2f
-- title:
--   Lattice Dual: exists int smul mem
-- statement:
--   The Lattice Dual construction uses the exists int smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFormDualTranslatedLatticeEqInverseTranspose.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFormDualTranslatedLatticeEqInverseTranspose.lean#L79-L87

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeSmulMem
import Definitions.hex_96.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual GlobalTheory.MeanDual.LatticeDual
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.MeanDual.LatticeDual.exists_int_smul_mem {j : ℕ} (Λ : Submodule (𝓞 E) (Fin j → E))
    (hΛ : Submodule.IsLattice E Λ) (x : Fin j → E) : ∃ n : ℤ, n ≠ 0 ∧ (n : E) • x ∈ Λ := by sorry
