-- Prove2me | Theorems.hex_f9.hex_a2.Thm_P2M_GlobalTheory_BlockCharInf_hasInfQ_mul__1b0577dfc161
-- name    : P2M_GlobalTheory_BlockCharInf_hasInfQ_mul__1b0577dfc161
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:18.536226+00:00
-- url     : https://prove2.me/theorems/f9a2054e-597f-5327-92ae-105946a66cf6
-- title:
--   P2 M Global Theory Block Char Inf has Inf Q mul  1b0577dfc161: P2 M Global Theory Block Char Inf has Inf Q mul  1b0577dfc161
-- statement:
--   The P2 M Global Theory Block Char Inf has Inf Q mul  1b0577dfc161 construction uses the P2 M Global Theory Block Char Inf has Inf Q mul  1b0577dfc161 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TotallyComplexHostE.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TotallyComplexHostE.lean#L14-L22

import Mathlib
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_e6.hex_71.Def_Formalism_LocalToGlobal_UnitaryNorms_CharShare
import Definitions.hex_00.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TotallyComplexHostE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.BlockCharInf
open Formalism.L2.Host Formalism.FrobeniusOrbits

theorem P2M_GlobalTheory_BlockCharInf_hasInfQ_mul__1b0577dfc161 {L I : Type} [Field L] [NumberField L] [Fintype I] {φ : I → L →+* ℂ} {χ χ' : HChar L}
    {a a' : I → ℚ} (h : χ.HasInfQ φ a) (h' : χ'.HasInfQ φ a') : (χ * χ').HasInfQ φ (a + a') := by sorry

alias «GlobalTheory».«BlockCharInf».«hasInfQ_mul'» := P2M_GlobalTheory_BlockCharInf_hasInfQ_mul__1b0577dfc161
