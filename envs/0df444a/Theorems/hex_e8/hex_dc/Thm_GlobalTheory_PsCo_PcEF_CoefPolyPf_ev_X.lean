-- Prove2me | Theorems.hex_e8.hex_dc.Thm_GlobalTheory_PsCo_PcEF_CoefPolyPf_ev_X
-- name    : GlobalTheory.PsCo.PcEF.CoefPolyPf.ev_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:56:01.036621+00:00
-- url     : https://prove2.me/theorems/e8dc044e-a5f8-5e7d-a3e6-38599775964d
-- title:
--   Coef Poly Pf: ev X
-- statement:
--   The Coef Poly Pf construction uses the ev X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean#L49-L51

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

theorem GlobalTheory.PsCo.PcEF.CoefPolyPf.ev_X (k : Mat n) (i : (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    ev k (MvPolynomial.X i) = Sum.elim (fun x : Fin n × Fin n => k x.1 x.2) (fun x => star (k x.1 x.2)) i := by sorry
