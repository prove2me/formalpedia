-- Prove2me | Theorems.hex_e2.hex_ad.Thm_GlobalTheory_SUWt_pi_dgm
-- name    : GlobalTheory.SUWt.pi_dgm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:20:26.949053+00:00
-- url     : https://prove2.me/theorems/e2ad72bb-7c8e-58c0-9f40-216fc8ea11d2
-- title:
--   SUWt: pi dgm
-- statement:
--   The SUWt construction uses the pi dgm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L112-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L112-L116

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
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
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {m : ℤ} {π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.SUWt.pi_dgm (he : Ext ε m π' π) (θ : Fin n → ℝ) (t : ℝ) (h : ∑ a, (θ a - t) = 0) :
    π (dgm θ) = Complex.exp (((t * m : ℝ) : ℂ) * Complex.I) • π' (dgm fun a => θ a - t) := by sorry
