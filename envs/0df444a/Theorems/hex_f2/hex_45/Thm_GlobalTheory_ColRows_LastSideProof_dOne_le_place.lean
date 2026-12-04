-- Prove2me | Theorems.hex_f2.hex_45.Thm_GlobalTheory_ColRows_LastSideProof_dOne_le_place
-- name    : GlobalTheory.ColRows.LastSideProof.dOne_le_place
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:29:19.583396+00:00
-- url     : https://prove2.me/theorems/f245ad3b-66f4-5935-b1e1-d01fbb720d6b
-- title:
--   Last Side Proof: d One le place
-- statement:
--   The Last Side Proof construction uses the d One le place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean#L208-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastSideLogBound.lean#L208-L262

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_6d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open GlobalTheory GlobalTheory.ColRows GlobalTheory.ColRows.LastSideProof
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R) (hW : W.Ok) (u : Word) (τ : X.Tau)
include hW

theorem GlobalTheory.ColRows.LastSideProof.dOne_le_place :
    ((GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum.dOne (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ) : ℤ) : ℚ) ≤
      3 * ((Br.d0 (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ) : ℤ) : ℚ) +
        ((W.hc u τ).u ⟨1, by have := R.m_add_three_le_k; omega⟩ - (W.hc u τ).v ⟨R.k - 2, by have := R.m_add_three_le_k; omega⟩ +
          5 / 2 - (R.k : ℚ)) +
        ((RowPar.of (W.hc u τ)).eAt (R.m - 1) - (RowPar.of (W.hc u τ)).eAt 0 - ((R.m : ℚ) - 1) * ((R.t : ℚ) + 1)) := by sorry
