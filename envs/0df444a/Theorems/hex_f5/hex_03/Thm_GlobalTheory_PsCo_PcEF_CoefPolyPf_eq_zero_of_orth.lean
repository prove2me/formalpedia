-- Prove2me | Theorems.hex_f5.hex_03.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_eq_zero_of_orth
-- name    : GlobalTheory.PsCo.PcEF.CoefPolyPf.eq_zero_of_orth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:05:25.496478+00:00
-- url     : https://prove2.me/theorems/f50340d3-a50e-5842-9423-d591ac1e1a5a
-- title:
--   Coef Poly Pf: eq zero of orth
-- statement:
--   The Coef Poly Pf construction uses the eq zero of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L176-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L176-L203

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

theorem GlobalTheory.PsCo.PcEF.CoefPolyPf.eq_zero_of_orth (g : KG ε → ℂ) (hg : Continuous g)
    (h0 : ∀ P : Poly n, ∫ h, ev (toMK h) P * g h ∂(muK ε) = 0) : g = 0 := by sorry
