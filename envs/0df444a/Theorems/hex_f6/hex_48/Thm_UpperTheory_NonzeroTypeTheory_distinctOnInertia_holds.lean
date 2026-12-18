-- Prove2me | Theorems.hex_f6.hex_48.Thm_UpperTheory_NonzeroTypeTheory_distinctOnInertia_holds
-- name    : UpperTheory.NonzeroTypeTheory.distinctOnInertia_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:24:43.724172+00:00
-- url     : https://prove2.me/theorems/f648f712-53dd-5668-93f9-7d65048e671a
-- title:
--   Nonzero Type Theory: distinct On Inertia holds
-- statement:
--   The Nonzero Type Theory construction uses the distinct On Inertia holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/DistinctCharacterUnits.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/DistinctCharacterUnits.lean#L23-L27

import Definitions.hex_45.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_FiniteDimensionalTranslationCoordinates
import Definitions.hex_d0.hex_b2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_DistinctCharacterUnits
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
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands UpperTheory.TNZ
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.NonzeroTypeTheory

theorem UpperTheory.NonzeroTypeTheory.distinctOnInertia_holds : DistinctOnUnitsDistinctOnInertia := by sorry
