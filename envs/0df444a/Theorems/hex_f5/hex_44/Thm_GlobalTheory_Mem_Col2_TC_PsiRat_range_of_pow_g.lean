-- Prove2me | Theorems.hex_f5.hex_44.Thm_GlobalTheory_Mem_Col2_TC_PsiRat_range_of_pow_g
-- name    : GlobalTheory.Mem.Col2.TC.PsiRat.range_of_pow_g
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:01:40.411355+00:00
-- url     : https://prove2.me/theorems/f544a593-02e2-5ca9-be38-6acea35da259
-- title:
--   Psi Rat: range of pow g
-- statement:
--   The Psi Rat construction uses the range of pow g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdditiveCharacterTypePrimesValuesCoefficientFiel.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdditiveCharacterTypePrimesValuesCoefficientFiel.lean#L24-L31

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_d6.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdditiveCharacterTypePrimesValuesCoefficientFiel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.PsiRat

theorem GlobalTheory.Mem.Col2.TC.PsiRat.range_of_pow_g (B : Base) (i : Fin 2) (z : ℂ) (hz : z ^ B.host.g i = 1) : ∃ r : B.LL, B.embLL r = z := by sorry
