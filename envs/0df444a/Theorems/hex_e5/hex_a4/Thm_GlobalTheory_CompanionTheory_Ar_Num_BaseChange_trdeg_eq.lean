-- Prove2me | Theorems.hex_e5.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_trdeg_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Num.BaseChange.trdeg_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:22:24.295009+00:00
-- url     : https://prove2.me/theorems/e5a46e6b-4c1a-5cde-9faa-8568275e43ae
-- title:
--   Base Change: trdeg eq
-- statement:
--   The Base Change construction uses the trdeg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelOverDvrExtension.lean#L135-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelOverDvrExtension.lean#L135-L198

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
open MvPolynomial

theorem GlobalTheory.CompanionTheory.Ar.Num.BaseChange.trdeg_eq {σ O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O'] [Algebra O O']
    [Algebra.IsAlgebraic O O'] (hinj : Function.Injective (algebraMap O O'))
    {P : Ideal (MvPolynomial σ O)} {P' : Ideal (MvPolynomial σ O')} [P.IsPrime] [P'.IsPrime]
    (hc : P'.comap (MvPolynomial.map (algebraMap O O')) = P)
    (hC : P.comap (C : O →+* MvPolynomial σ O) = ⊥)
    (hC' : P'.comap (C : O' →+* MvPolynomial σ O') = ⊥) :
    Algebra.trdeg O' (MvPolynomial σ O' ⧸ P') = Algebra.trdeg O (MvPolynomial σ O ⧸ P) := by sorry
