-- Prove2me | Theorems.hex_db.hex_9f.Thm_MoserTardos_Inst_not_mem_nbr_self
-- name    : MoserTardos.Inst.not_mem_nbr_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:36:55.977862+00:00
-- url     : https://prove2.me/theorems/db9f7638-4b39-5ce8-9510-fc4d6cc41e41
-- title:
--   Inst: not mem nbr self
-- statement:
--   The Inst construction uses the not mem nbr self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean#L89-L90
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean#L89-L90

module
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)

theorem MoserTardos.Inst.not_mem_nbr_self (j : Fin n) : j ∉ I.nbr j := by sorry
