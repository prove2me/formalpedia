-- Prove2me | Theorems.hex_e0.hex_de.Thm_GlobalTheory_HoweAllPlaces_eq_bot_of_subsingleton
-- name    : GlobalTheory.HoweAllPlaces.eq_bot_of_subsingleton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:24:27.264698+00:00
-- url     : https://prove2.me/theorems/e0de463d-2c92-5ea6-95e8-e4ff51e8d2ee
-- title:
--   Howe All Places: eq bot of subsingleton
-- statement:
--   The Howe All Places construction uses the eq bot of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationCmExtension.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationCmExtension.lean#L17-L31

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSBZero
import Definitions.hex_db.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueMaximal
import Definitions.hex_e0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationCmExtension
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.Published
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.HoweAllPlaces

theorem GlobalTheory.HoweAllPlaces.eq_bot_of_subsingleton {D : Type} [Subsingleton D] (S P : Submodule ℂ (D → ℂ)) (hP : P ≤ S) (hne : P ≠ S) :
    P = ⊥ := by sorry
