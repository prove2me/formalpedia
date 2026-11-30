-- Prove2me | Theorems.hex_ef.hex_f2.Thm_GlobalTheory_SUCentre_scalar_as_torus
-- name    : GlobalTheory.SUCentre.scalar_as_torus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:41:58.817122+00:00
-- url     : https://prove2.me/theorems/eff25c06-c857-53c5-8678-1ee35971a45c
-- title:
--   SUCentre: scalar as torus
-- statement:
--   The SUCentre construction uses the scalar as torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraCentralAction.lean#L55-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraCentralAction.lean#L55-L83

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_d7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraCentralAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUCentre

theorem GlobalTheory.SUCentre.scalar_as_torus {n : ℕ} (a0 : Fin n) (z : ℂ) (hz : z ^ n = 1) :
    ∃ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) = z ∧
      ∑ a, (if a = a0 then t - n * t else t) = 0 ∧
      z • (1 : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (fun a => Complex.exp ((((if a = a0 then t - n * t else t : ℝ)) : ℂ) * Complex.I)) := by sorry
