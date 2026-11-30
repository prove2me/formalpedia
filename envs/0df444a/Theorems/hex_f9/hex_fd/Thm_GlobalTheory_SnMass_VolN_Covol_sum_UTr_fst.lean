-- Prove2me | Theorems.hex_f9.hex_fd.Thm_GlobalTheory_SnMass_VolN_Covol_sum_UTr_fst
-- name    : GlobalTheory.SnMass.VolN.Covol.sum_UTr_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:02:01.581755+00:00
-- url     : https://prove2.me/theorems/f9fd570b-f691-5cbc-94e8-846485bb7c47
-- title:
--   Covol: sum UTr fst
-- statement:
--   The Covol construction uses the sum UTr fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalBlockCovolumesProd.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalBlockCovolumesProd.lean#L9-L19

import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockCovolumesProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.Covol

theorem GlobalTheory.SnMass.VolN.Covol.sum_UTr_fst (r : ℕ) (u : Fin r → ℝ) :
    ∑ p : UTr r, u p.1.1 = ∑ a : Fin r, ((r - 1 - (a : ℕ) : ℕ) : ℝ) * u a := by sorry
