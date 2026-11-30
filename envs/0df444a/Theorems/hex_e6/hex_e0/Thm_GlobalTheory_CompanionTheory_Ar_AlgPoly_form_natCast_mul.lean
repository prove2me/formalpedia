-- Prove2me | Theorems.hex_e6.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_natCast_mul
-- name    : GlobalTheory.CompanionTheory.Ar.AlgPoly.form_natCast_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:30:31.848857+00:00
-- url     : https://prove2.me/theorems/e6e0ae37-fda3-4ec0-bbc3-6c9f350c5c8a
-- title:
--   Alg Poly: form nat Cast mul
-- statement:
--   The Alg Poly construction uses the form nat Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean#L55-L61

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.AlgPoly.form_natCast_mul {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (n : ℕ) :
    IsMultiHomog (f * (n : MRing ι)) a := by sorry
