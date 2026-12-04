-- Prove2me | Theorems.hex_f3.hex_4f.Thm_GlobalTheory_WeylMinorDual_rowGen_gdet
-- name    : GlobalTheory.WeylMinorDual.rowGen_gdet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:54:35.861234+00:00
-- url     : https://prove2.me/theorems/f34f0d3b-1f9c-5e8c-a60e-e536008269c0
-- title:
--   Weyl Minor Dual: row Gen gdet
-- statement:
--   The Weyl Minor Dual construction uses the row Gen gdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L18-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L18-L46

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.WeylMinorDual
open Formalism.GradedWeylDivisibility

theorem GlobalTheory.WeylMinorDual.rowGen_gdet (R : Type) [CommRing R] (n : ℕ) (a b : Fin n) :
    rowGen R a b (gdet R n) =
      Polynomial.C (gdet R n) * Polynomial.map C (1 + if a = b then Polynomial.X else (0 : Polynomial R)) := by sorry
