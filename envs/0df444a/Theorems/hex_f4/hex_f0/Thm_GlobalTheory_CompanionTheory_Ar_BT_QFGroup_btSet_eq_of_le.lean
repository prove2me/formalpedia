-- Prove2me | Theorems.hex_f4.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_BT_QFGroup_btSet_eq_of_le
-- name    : GlobalTheory.CompanionTheory.Ar.BT.QFGroup.btSet_eq_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:38:54.468653+00:00
-- url     : https://prove2.me/theorems/f4f035a0-96b9-569b-9715-2c148cb90967
-- title:
--   QFGroup: bt Set eq of le
-- statement:
--   The QFGroup construction uses the bt Set eq of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BtOrderEqOfLe.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BtOrderEqOfLe.lean#L14-L31

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_4e.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularAtTranslateStatement
import Definitions.hex_0c.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslateIntoSmallerOpenStatement
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqOfLe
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

theorem GlobalTheory.CompanionTheory.Ar.BT.QFGroup.btSet_eq_of_le (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (U U' : Γ.G.left.Opens)
    (hU : Γ.IsFinOpenSub U) (hU' : Γ.IsFinOpenSub U') (hle : U' ≤ U) :
    Γ.btSet U = Γ.btSet U' := by sorry
