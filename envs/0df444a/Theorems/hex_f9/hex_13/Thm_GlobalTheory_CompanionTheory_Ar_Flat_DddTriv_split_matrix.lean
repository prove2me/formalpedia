-- Prove2me | Theorems.hex_f9.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_split_matrix
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.split_matrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:13:44.757034+00:00
-- url     : https://prove2.me/theorems/f9133786-837b-4f02-8ead-c39d0805a1b2
-- title:
--   Ddd Triv: split matrix
-- statement:
--   The Ddd Triv construction uses the split matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L220-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean#L220-L258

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
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.split_matrix {R : Subring Ω} {ϖ : Ω} {r N : ℕ} (L : Submodule R E) {v : Fin r → E}
    (hv : LinearIndependent Ω v) (hL : L = Submodule.span R (Set.range v)) (Jl : E →ₗ[Ω] (Fin N → Ω))
    (Rm : (Fin N → Ω) →ₗ[Ω] E) (h1 : ∀ k, Rm (Pi.single k 1) ∈ L)
    (h2 : ∀ w ∈ L, ∃ w' ∈ L, Rm (Jl w) = w + ϖ • w') :
    ∃ P : Matrix (Fin r) (Fin N) Ω, IntM R P ∧ CongM R ϖ (P * Mat Jl v) 1 := by sorry
