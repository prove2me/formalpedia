-- Prove2me | Theorems.hex_e3.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_minorIJ_eq_submatrix
-- name    : GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.minorIJ_eq_submatrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:24.497141+00:00
-- url     : https://prove2.me/theorems/e361f8a4-14fd-52e9-b19d-ede53312c14c
-- title:
--   Schur Calc: minor IJ eq submatrix
-- statement:
--   The Schur Calc construction uses the minor IJ eq submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MinorIJEqSubmatrix.lean#L15-L24

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.minorIJ_eq_submatrix {k m : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (I J : Finset (Fin N))
    (g g' : Fin k ⊕ Fin m → Fin N) (hI : I.card = k + m) (hJ : J.card = k + m)
    (hg : ∀ x, g x ∈ I) (hg' : ∀ x, g' x ∈ J)
    (sg : StrictMono (g ∘ finSumFinEquiv.symm)) (sg' : StrictMono (g' ∘ finSumFinEquiv.symm)) :
    minorIJ X I J = (X.submatrix g g').det := by sorry
