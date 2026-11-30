-- Prove2me | Theorems.hex_ee.hex_80.Thm_MoserTardos_sum_prod_subtype
-- name    : MoserTardos.sum_prod_subtype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:05.491844+00:00
-- url     : https://prove2.me/theorems/ee80ddd5-f152-4228-bcbc-015f588c301f
-- title:
--   Moser Tardos: sum prod subtype
-- statement:
--   The Moser Tardos construction uses the sum prod subtype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean#L43-L46
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean#L43-L46

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] {Q : κ → α → ℝ}

theorem MoserTardos.sum_prod_subtype (hQ : IsPMF Q) (p : κ → Prop) [DecidablePred p] :
    ∑ a : ({k // p k} → α), ∏ k : {k // p k}, Q k (a k) = 1 := by sorry
