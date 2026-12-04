-- Prove2me | Theorems.hex_e6.hex_1f.Thm_GlobalTheory_ConjPlaceOff_conjIdeal_eq
-- name    : GlobalTheory.ConjPlaceOff.conjIdeal_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:27:15.871561+00:00
-- url     : https://prove2.me/theorems/e61f380b-9549-58d0-a753-605e6fc1ca28
-- title:
--   Conj Place Off: conj Ideal eq
-- statement:
--   The Conj Place Off construction uses the conj Ideal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConjugateSplitPlaceOffStableSet.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConjugateSplitPlaceOffStableSet.lean#L60-L62

import Mathlib
import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_a3.hex_1e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSqAbsNormOfInert
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateSplitPlaceOffStableSet
import Theorems.hex_9c.hex_fb.Thm_Formalism_DivisionValues_GluingInclusion_conjIdeal_eq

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

theorem GlobalTheory.ConjPlaceOff.conjIdeal_eq (D : D7) (P : PlE D.host) :
    Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) P.asIdeal = (conjPl D P).asIdeal := by sorry
