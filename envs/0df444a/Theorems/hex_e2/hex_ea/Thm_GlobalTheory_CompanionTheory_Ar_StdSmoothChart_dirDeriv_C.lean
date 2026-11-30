-- Prove2me | Theorems.hex_e2.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_dirDeriv_C
-- name    : GlobalTheory.CompanionTheory.Ar.StdSmoothChart.dirDeriv_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:16:05.621829+00:00
-- url     : https://prove2.me/theorems/e2ea0e58-90ff-47c3-a8cf-2dfec8e76f50
-- title:
--   Std Smooth Chart: dir Deriv C
-- statement:
--   The Std Smooth Chart construction uses the dir Deriv C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L35-L37

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R ι : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Ar.StdSmoothChart.dirDeriv_C [Fintype ι] (ψ : R →+* ℂ) (x v : ι → ℂ) (a : R) :
    dirDeriv ψ x v (C a) = 0 := by sorry
