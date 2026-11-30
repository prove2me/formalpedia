-- Prove2me | Theorems.hex_f2.hex_e6.Thm_GlobalTheory_CompanionTheory_CellChar_prod_row
-- name    : GlobalTheory.CompanionTheory.CellChar.prod_row
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:16:07.742942+00:00
-- url     : https://prove2.me/theorems/f2e6325b-c63f-5187-b894-c3d5b4d90d9c
-- title:
--   Cell Char: prod row
-- statement:
--   The Cell Char construction uses the prod row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RefinedBlockOrderCompat.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RefinedBlockOrderCompat.lean#L18-L29

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_c3.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RefinedBlockOrderCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical leviPar normLeviParSqrtModular)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellChar
variable {α β' : Type} [Fintype α] [LinearOrder α] [Fintype β'] [LinearOrder β']
  {c : α → β' → Type} [∀ i j, Fintype (c i j)]

theorem GlobalTheory.CompanionTheory.CellChar.prod_row (i : α) (S : β' → Prop) [DecidablePred S] {G : Type} [CommMonoid G] (a : G) :
    ∏ q : (Σ i, Σ j, c i j), (if q.1 = i ∧ S q.2.1 then a else 1) =
      a ^ (∑ b with S b, Fintype.card (c i b)) := by sorry
