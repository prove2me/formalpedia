-- Prove2me | Theorems.hex_db.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_map_quot_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.map_quot_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:12:50.763175+00:00
-- url     : https://prove2.me/theorems/dbb74b79-6251-534e-8886-b295bef51626
-- title:
--   Ddd Triv: map quot eq
-- statement:
--   The Ddd Triv construction uses the map quot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L33-L44

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.map_quot_eq {R : Subring Ω} {ϖ : Ω} (hϖ : ϖ ∈ R) {m n : Type} {M N : Matrix m n R}
    (h : CongM R ϖ (M.map R.subtype) (N.map R.subtype)) :
    M.map (Ideal.Quotient.mk (Ideal.span {(⟨ϖ, hϖ⟩ : R)})) =
      N.map (Ideal.Quotient.mk (Ideal.span {(⟨ϖ, hϖ⟩ : R)})) := by sorry
