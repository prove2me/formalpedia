-- Prove2me | Theorems.hex_f8.hex_ea.Thm_GlobalTheory_ColNorms_SumBound_pairAt_self_nonneg
-- name    : GlobalTheory.ColNorms.SumBound.pairAt_self_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:38.786616+00:00
-- url     : https://prove2.me/theorems/f8ea3578-29aa-5f56-a8ae-2a9c4268a12e
-- title:
--   Sum Bound: pair At self nonneg
-- statement:
--   The Sum Bound construction uses the pair At self nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAtInvNatSmulSelf.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAtInvNatSmulSelf.lean#L49-L56

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAtInvNatSmulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.SumBound
open NumberField IsDedekindDomain
open Formalism.L2.DIV Formalism.L2.Col GlobalTheory.ColNorms
open scoped ComplexOrder Matrix
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (v : InfinitePlace K)

theorem GlobalTheory.ColNorms.SumBound.pairAt_self_nonneg (h : PosAt S v) (x : S.V) : 0 ≤ (S.pairAt v x x).re := by sorry
