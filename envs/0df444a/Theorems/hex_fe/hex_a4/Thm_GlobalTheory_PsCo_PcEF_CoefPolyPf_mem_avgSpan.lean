-- Prove2me | Theorems.hex_fe.hex_a4.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_mem_avgSpan
-- name    : GlobalTheory.PsCo.PcEF.CoefPolyPf.mem_avgSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:23.268371+00:00
-- url     : https://prove2.me/theorems/fea4eb80-9109-5638-98b0-13048177052d
-- title:
--   Coef Poly Pf: mem avg Span
-- statement:
--   The Coef Poly Pf construction uses the mem avg Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L230-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L230-L249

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

theorem GlobalTheory.PsCo.PcEF.CoefPolyPf.mem_avgSpan {T : Mat n → (W →L[ℂ] W)} (hT : Formalism.MainNotions.S.IsURepOn (Formalism.REAL.Kset ε) T) (v : W) :
    v ∈ avgSpan ε T v := by sorry
