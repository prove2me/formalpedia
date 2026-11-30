-- Prove2me | Theorems.hex_db.hex_97.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCoprimeMaximalIdeal_factorCount
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalCoprimeMaximalIdeal_factorCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:28:13.728178+00:00
-- url     : https://prove2.me/theorems/db97bdfe-d622-43d2-b4be-ad95c8187e97
-- title:
--   Tanner Lifted Product: lps Original Coprime Maximal Ideal factor Count
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Coprime Maximal Ideal factor Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussBranches.lean#L454-L464
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussBranches.lean#L454-L464

import Definitions.hex_5b.hex_3f.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussNormalization
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Definitions.hex_1a.hex_a2.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussBranches
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalCoprimeMaximalIdeal_factorCount
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I J : Ideal R) [I.IsMaximal] [J.IsMaximal] (hc : IsCoprime I J) :
    (UniqueFactorizationMonoid.normalizedFactors (I*J)).count I = 1 := by sorry
