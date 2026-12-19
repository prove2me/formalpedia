-- Prove2me | Theorems.hex_f3.hex_22.Thm_P2M_UpperTheory_TNZ_Isotypic__proj_self_of_mem_f86f2d5ddbc4
-- name    : P2M_UpperTheory_TNZ_Isotypic__proj_self_of_mem_f86f2d5ddbc4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:28:48.395179+00:00
-- url     : https://prove2.me/theorems/f322b04e-83ee-54d7-af9b-035ab3229ad5
-- title:
--   P2 M Upper Theory TNZ Isotypic  proj self of mem f86f2d5ddbc4: P2 M Upper Theory TNZ Isotypic  proj self of mem f86f2d5ddbc4
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  proj self of mem f86f2d5ddbc4 construction uses the P2 M Upper Theory TNZ Isotypic  proj self of mem f86f2d5ddbc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L70-L72

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [Fintype Γ]

theorem P2M_UpperTheory_TNZ_Isotypic__proj_self_of_mem_f86f2d5ddbc4 (R : Γ →* Module.End ℂ V) (χ : Γ →* ℂˣ) {v : V} (hv : v ∈ eigSub R χ) :
    proj R χ v = v := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«proj_self_of_mem» := P2M_UpperTheory_TNZ_Isotypic__proj_self_of_mem_f86f2d5ddbc4
