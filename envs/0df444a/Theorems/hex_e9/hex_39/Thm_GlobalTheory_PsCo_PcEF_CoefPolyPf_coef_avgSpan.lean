-- Prove2me | Theorems.hex_e9.hex_39.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_coef_avgSpan
-- name    : GlobalTheory.PsCo.PcEF.CoefPolyPf.coef_avgSpan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:04:52.595672+00:00
-- url     : https://prove2.me/theorems/e9395d6b-eea8-554f-90ce-83c75572139d
-- title:
--   Coef Poly Pf: coef avg Span
-- statement:
--   The Coef Poly Pf construction uses the coef avg Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L251-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L251-L285

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

theorem GlobalTheory.PsCo.PcEF.CoefPolyPf.coef_avgSpan {T : Mat n → (W →L[ℂ] W)} (hT : Formalism.MainNotions.S.IsURepOn (Formalism.REAL.Kset ε) T) (v w : W) {x : W}
    (hx : x ∈ avgSpan ε T v) : ∃ Q : Poly n, ∀ k ∈ Formalism.REAL.Kset ε, ⟪w, T k x⟫_ℂ = ev k Q := by sorry
