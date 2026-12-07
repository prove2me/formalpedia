-- Prove2me | Theorems.hex_db.hex_80.Thm_GlobalTheory_ConjNorm_mul_dvd_norm
-- name    : GlobalTheory.ConjNorm.mul_dvd_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:02:04.724956+00:00
-- url     : https://prove2.me/theorems/db8086de-2be8-52b0-a795-6da540643ff1
-- title:
--   Conj Norm: mul dvd norm
-- statement:
--   The Conj Norm construction uses the mul dvd norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDvdNorm.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDvdNorm.lean#L67-L71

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

theorem GlobalTheory.ConjNorm.mul_dvd_norm [Module.Free A S] [Module.Finite A S] {D : Type*} [CommRing D] (φ₁ φ₂ : S →+* D)
    (h : ∀ a, φ₂ (algebraMap A S a) = φ₁ (algebraMap A S a)) (c : S) (hc : IsUnit (φ₂ c - φ₁ c)) (x : S) :
    φ₁ x * φ₂ x ∣ φ₁ (algebraMap A S (Algebra.norm A x)) := by sorry
