-- Prove2me | Theorems.hex_fe.hex_19.Thm_MoserTardos_Inst_mem_nbrIncl_comm
-- name    : MoserTardos.Inst.mem_nbrIncl_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:38:15.627215+00:00
-- url     : https://prove2.me/theorems/fe195a21-bbdb-400c-bc7e-2339d2ce05e5
-- title:
--   Inst: mem nbr Incl comm
-- statement:
--   The Inst construction uses the mem nbr Incl comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L43-L49
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/WitnessTree.lean#L43-L49

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)

theorem MoserTardos.Inst.mem_nbrIncl_comm {x y : Fin n} : x ∈ I.nbrIncl y → y ∈ I.nbrIncl x := by sorry
