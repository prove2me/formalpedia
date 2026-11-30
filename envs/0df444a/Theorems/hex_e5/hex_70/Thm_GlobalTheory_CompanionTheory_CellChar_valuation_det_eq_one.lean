-- Prove2me | Theorems.hex_e5.hex_70.Thm_GlobalTheory_CompanionTheory_CellChar_valuation_det_eq_one
-- name    : GlobalTheory.CompanionTheory.CellChar.valuation_det_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:24:13.13102+00:00
-- url     : https://prove2.me/theorems/e5700bc2-cbd6-416a-9f1d-d9e37f604b2c
-- title:
--   Cell Char: valuation det eq one
-- statement:
--   The Cell Char construction uses the valuation det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RefinedBlockOrderCompat.lean#L118-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RefinedBlockOrderCompat.lean#L118-L132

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
open ValuativeRel GroundTheory.Automorphic.GLnLocal
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}

theorem GlobalTheory.CompanionTheory.CellChar.valuation_det_eq_one {n : Type} [Fintype n] [DecidableEq n] (A : GL n k)
    (h1 : ∀ a b, (A : Matrix n n k) a b ∈ (valuation k).integer)
    (h2 : ∀ a b, ((A⁻¹ : GL n k) : Matrix n n k) a b ∈ (valuation k).integer) :
    valuation k ((Matrix.GeneralLinearGroup.det A : kˣ) : k) = 1 := by sorry
