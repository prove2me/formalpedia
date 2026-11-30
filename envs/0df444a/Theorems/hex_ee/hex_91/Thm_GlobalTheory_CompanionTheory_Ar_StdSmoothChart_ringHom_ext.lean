-- Prove2me | Theorems.hex_ee.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_ringHom_ext
-- name    : GlobalTheory.CompanionTheory.Ar.StdSmoothChart.ringHom_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:15:17.045228+00:00
-- url     : https://prove2.me/theorems/ee91c9bb-934c-4508-aa2f-1e4d92efbc25
-- title:
--   Std Smooth Chart: ring Hom ext
-- statement:
--   The Std Smooth Chart construction uses the ring Hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L102-L107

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
variable {R A ι σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]

theorem GlobalTheory.CompanionTheory.Ar.StdSmoothChart.ringHom_ext (P : Algebra.SubmersivePresentation R A ι σ) {χ χ' : A →+* ℂ}
    (h : ∀ p : MvPolynomial ι R, χ (algebraMap P.Ring A p) = χ' (algebraMap P.Ring A p)) :
    χ = χ' := by sorry
