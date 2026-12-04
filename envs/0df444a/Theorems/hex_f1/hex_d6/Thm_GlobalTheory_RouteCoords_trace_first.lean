-- Prove2me | Theorems.hex_f1.hex_d6.Thm_GlobalTheory_RouteCoords_trace_first
-- name    : GlobalTheory.RouteCoords.trace_first
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:19:22.927602+00:00
-- url     : https://prove2.me/theorems/f1d6a415-f33d-5679-a360-aa584819273c
-- title:
--   Route Coords: trace first
-- statement:
--   The Route Coords construction uses the trace first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedHermitianFormQuadSumEqTrace.lean#L132-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrientedHermitianFormQuadSumEqTrace.lean#L132-L140

import Mathlib
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.WeilM
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.RouteCoords
variable {A : Type} [CommRing A] (c : A →+* A) {n a b : ℕ}

theorem GlobalTheory.RouteCoords.trace_first (g gi : Matrix (Fin n) (Fin n) A) (q : Matrix (Fin a) (Fin a) A) (hg : (g.map c)ᵀ = g)
    (hgi : gi * g = 1) (X X' : Matrix (Fin n) (Fin a) A) :
    (gi * ((X'ᵀ * g).map c)ᵀ * q * (Xᵀ * g)).trace = (X * qᵀ * (X'.map c)ᵀ * gᵀ).trace := by sorry
