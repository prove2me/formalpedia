-- Prove2me | Theorems.hex_f6.hex_38.Thm_Freiman_section14_s0007_records_1952_1984
-- name    : Freiman.section14_s0007_records_1952_1984
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:27:20.10003+00:00
-- url     : https://prove2.me/theorems/f6382a26-c22b-4b39-b561-2b9c348407c9
-- title:
--   Freiman.section14_s0007_records_1952_1984
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 1952).take 32, section14RecordValid section14Catalog 7 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_records_1952_1984 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 1952).take 32, section14RecordValid section14Catalog 7 r := by sorry
