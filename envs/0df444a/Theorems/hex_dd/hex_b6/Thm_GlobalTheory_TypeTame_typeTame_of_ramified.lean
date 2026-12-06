-- Prove2me | Theorems.hex_dd.hex_b6.Thm_GlobalTheory_TypeTame_typeTame_of_ramified
-- name    : GlobalTheory.TypeTame.typeTame_of_ramified
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:49:23.505944+00:00
-- url     : https://prove2.me/theorems/ddb61ae9-78ff-50cc-98ca-a2ecb03130dd
-- title:
--   Type Tame: type Tame of ramified
-- statement:
--   The Type Tame construction uses the type Tame of ramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameRamifiedTypeAtPlace.lean#L21-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameRamifiedTypeAtPlace.lean#L21-L84

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjSPV
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharRamifiedOfRamifiedLocalComponentStatement
import Definitions.hex_d3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRealSubfieldPlaceInRamifiedSetStatement
import Definitions.hex_52.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOrIsConjPlaceOfOverSplitPlaceStatement
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugateSplitPlaceEqConjugatePlaceAndEmbeddingStatement
import Definitions.hex_f4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPlaceParahoricSubgroupCharacterStatement
import Definitions.hex_6a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorAtSplitPlaceIsotyStatement
import Definitions.hex_c1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsParahoricTypeVectorOfUpperParahoricEigenStatement
import Definitions.hex_3f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelCharacterAtConjugateSplitPlaceStatement
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsParahoricTypeVectorAtConjugatePlaceStatement
import Definitions.hex_28.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameRamifiedTypeAtPlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField
  IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TypeTame

theorem GlobalTheory.TypeTame.typeTame_of_ramified : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), ∀ S : Reading P.T, IsTrue P S → ∀ i w hw, (∀ k, w ∉ placesOver D.host.E (D.host.g k)) → GlobalTheory.SplitWeil.IsTame (S i w hw).mu → ¬ GlobalTheory.SplitWeil.IsUnram (S i w hw).mu → TypeTame S i w hw := by sorry
