-- Prove2me | Theorems.hex_e9.hex_16.Thm_GlobalTheory_FockParseval_conj_wt
-- name    : GlobalTheory.FockParseval.conj_wt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:48:18.974395+00:00
-- url     : https://prove2.me/theorems/e9164e55-4671-4dfb-8914-1cb9904a80db
-- title:
--   Fock Parseval: conj wt
-- statement:
--   The Fock Parseval construction uses the conj wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalUnitMono.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrthonormalUnitMono.lean#L20-L20

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_8f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalUnitMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FockParseval
open MvPolynomial GlobalTheory.FockSeq
variable {σ : Type} [DecidableEq σ]
omit [DecidableEq σ]

theorem GlobalTheory.FockParseval.conj_wt (α : σ →₀ ℕ) : (starRingEnd ℂ) (wt α) = wt α := by sorry
