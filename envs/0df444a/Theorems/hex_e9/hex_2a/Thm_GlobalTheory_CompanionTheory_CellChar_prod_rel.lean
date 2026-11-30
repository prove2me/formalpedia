-- Prove2me | Theorems.hex_e9.hex_2a.Thm_GlobalTheory_CompanionTheory_CellChar_prod_rel
-- name    : GlobalTheory.CompanionTheory.CellChar.prod_rel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:15:59.690775+00:00
-- url     : https://prove2.me/theorems/e92a2ebc-17f8-52bc-9037-9b90bec44dcf
-- title:
--   Cell Char: prod rel
-- statement:
--   The Cell Char construction uses the prod rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RefinedBlockOrderCompat.lean#L31-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RefinedBlockOrderCompat.lean#L31-L62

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

theorem GlobalTheory.CompanionTheory.CellChar.prod_rel {G : Type} [CommGroupWithZero G] (v : (Σ i, Σ j, c i j) → G) (hv : ∀ q, v q ≠ 0) :
    ∏ p : (Σ i, Σ j, c i j), ∏ q : (Σ i, Σ j, c i j),
        (if q.1 = p.1 ∧ p.2.1 < q.2.1 then v p / v q else 1) =
      ∏ i, ∏ j, (∏ t, v ⟨i, j, t⟩) ^ modExp (c i) j := by sorry
