-- Prove2me | Theorems.hex_dd.hex_4d.Thm_MacMahon_witness_facts
-- name    : MacMahon.witness_facts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:12:26.765264+00:00
-- url     : https://prove2.me/theorems/dd4d8451-d77a-575d-9095-116354d877fa
-- title:
--   Mac Mahon: witness facts
-- statement:
--   The Mac Mahon construction uses the witness facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Witness.lean#L10-L13
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Witness.lean#L10-L13

module
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_04.hex_94.Def_MacMahon_WitnessData
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon

theorem MacMahon.witness_facts : ∀ b : Fin 10, ∀ i j : Label, i ≠ j →
    Function.Injective (witness b i j) ∧ ∀ k : Slot,
      winner b (witness b i j k) = 1 ∧
      HasCorner (witness b i j k) (cornerAt i j k) := by sorry
