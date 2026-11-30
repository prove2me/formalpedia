-- Prove2me | Theorems.hex_db.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_BT_genericBaseChange_ringHom_eq
-- name    : GlobalTheory.CompanionTheory.Ar.BT.genericBaseChange_ringHom_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:06:13.08161+00:00
-- url     : https://prove2.me/theorems/dba03d9b-b842-5c5b-b206-45b5e8c985f2
-- title:
--   BT: generic Base Change ring Hom eq
-- statement:
--   The BT construction uses the generic Base Change ring Hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BaseChangePointsCompat.lean#L11-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BaseChangePointsCompat.lean#L11-L38

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_d2.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT

theorem GlobalTheory.CompanionTheory.Ar.BT.genericBaseChange_ringHom_eq {R : Type} [CommRing R] [IsDomain R]
    {R' : Type} [CommRing R'] [IsDomain R'] [Algebra R R'] {B : Type} [CommRing B]
    (i : R →+* B) (j : B →+* FractionRing R) (j' : B →+* FractionRing R')
    (κ : FractionRing R →+* FractionRing R')
    (hκ : κ.comp (algebraMap R _) = (algebraMap R' _).comp (algebraMap R R'))
    (hj : Function.Injective j) (hji : j.comp i = algebraMap R _)
    (hj'i : j'.comp i = (algebraMap R' _).comp (algebraMap R R')) :
    j' = κ.comp j := by sorry
