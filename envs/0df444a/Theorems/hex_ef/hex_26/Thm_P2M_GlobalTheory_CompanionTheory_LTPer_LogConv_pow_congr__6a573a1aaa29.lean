-- Prove2me | Theorems.hex_ef.hex_26.Thm_P2M_GlobalTheory_CompanionTheory_LTPer_LogConv_pow_congr__6a573a1aaa29
-- name    : P2M_GlobalTheory_CompanionTheory_LTPer_LogConv_pow_congr__6a573a1aaa29
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:03.686844+00:00
-- url     : https://prove2.me/theorems/ef260385-a8d6-5612-b490-9f134be3de63
-- title:
--   P2 M Global Theory Companion Theory LTPer Log Conv pow congr  6a573a1aaa29: P2 M Global Theory Companion Theory LTPer Log Conv pow congr  6a573a1aaa29
-- statement:
--   The P2 M Global Theory Companion Theory LTPer Log Conv pow congr  6a573a1aaa29 construction uses the P2 M Global Theory Companion Theory LTPer Log Conv pow congr  6a573a1aaa29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateScaledIterateTends.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateScaledIterateTends.lean#L95-L103

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_2d.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateScaledIterateTends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogConv
variable {B : Type} [CommRing B] {S : Subring B} {ϖ : B} {J : Ideal B}
variable {F : ℕ → Ideal B}

theorem P2M_GlobalTheory_CompanionTheory_LTPer_LogConv_pow_congr__6a573a1aaa29 {y z : B} (hy : y ∈ S) (hz : z ∈ S) (h : ∃ s ∈ S, y - z = ϖ * s) (e : ℕ) :
    ∃ s ∈ S, y ^ e - z ^ e = ϖ * s := by sorry

alias «GlobalTheory».«CompanionTheory».«LTPer».«LogConv».«pow_congr'» := P2M_GlobalTheory_CompanionTheory_LTPer_LogConv_pow_congr__6a573a1aaa29
