-- Prove2me | Theorems.hex_ed.hex_f8.Thm_P2M_GlobalTheory_ConjPlaceOff_isConjPl_conjPl__c3d6960b4fff
-- name    : P2M_GlobalTheory_ConjPlaceOff_isConjPl_conjPl__c3d6960b4fff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:00:59.528395+00:00
-- url     : https://prove2.me/theorems/edf8994f-f3a9-5119-80f6-f7cc1791edba
-- title:
--   P2 M Global Theory Conj Place Off is Conj Pl conj Pl  c3d6960b4fff: P2 M Global Theory Conj Place Off is Conj Pl conj Pl  c3d6960b4fff
-- statement:
--   The P2 M Global Theory Conj Place Off is Conj Pl conj Pl  c3d6960b4fff construction uses the P2 M Global Theory Conj Place Off is Conj Pl conj Pl  c3d6960b4fff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConjugateSplitPlaceOffStableSet.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConjugateSplitPlaceOffStableSet.lean#L55-L58

import Mathlib
import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_a3.hex_1e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSqAbsNormOfInert
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateSplitPlaceOffStableSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw Formalism.IndefR.NX
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjPlaceOff
open Formalism.HermitianLattices.Ext.L3

theorem P2M_GlobalTheory_ConjPlaceOff_isConjPl_conjPl__c3d6960b4fff (D : D7) (P : PlE D.host) : IsConjPl D.host (conjPl D P) P := by sorry

alias «GlobalTheory».«ConjPlaceOff».«isConjPl_conjPl'» := P2M_GlobalTheory_ConjPlaceOff_isConjPl_conjPl__c3d6960b4fff
