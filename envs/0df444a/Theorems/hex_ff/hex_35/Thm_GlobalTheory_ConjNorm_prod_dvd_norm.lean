-- Prove2me | Theorems.hex_ff.hex_35.Thm_GlobalTheory_ConjNorm_prod_dvd_norm
-- name    : GlobalTheory.ConjNorm.prod_dvd_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:02:13.241197+00:00
-- url     : https://prove2.me/theorems/ff356de5-59d8-51fd-90ef-dd05c10d5122
-- title:
--   Conj Norm: prod dvd norm
-- statement:
--   The Conj Norm construction uses the prod dvd norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDvdNorm.lean#L44-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDvdNorm.lean#L44-L61

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_ea.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedPeriodAinfUnit
import Definitions.hex_2b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyClosureHomTiltField
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per
open GlobalTheory GlobalTheory.ConjNorm
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

theorem GlobalTheory.ConjNorm.prod_dvd_norm [Module.Free A S] [Module.Finite A S] {D m : Type*} [CommRing D] [Fintype m] [DecidableEq m]
    (φ : m → S →+* D) (ψ : A →+* D) (h : ∀ i a, φ i (algebraMap A S a) = ψ a) (c : m → S)
    (hc : IsUnit (Matrix.of fun i k => φ i (c k)).det) (x : S) : ∏ i, φ i x ∣ ψ (Algebra.norm A x) := by sorry
