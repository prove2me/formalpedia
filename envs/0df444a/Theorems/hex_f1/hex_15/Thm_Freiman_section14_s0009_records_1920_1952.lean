-- Prove2me | Theorems.hex_f1.hex_15.Thm_Freiman_section14_s0009_records_1920_1952
-- name    : Freiman.section14_s0009_records_1920_1952
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T21:07:18.677599+00:00
-- url     : https://prove2.me/theorems/f11574d8-df5d-4926-91a4-236a815fd9db
-- title:
--   Freiman.section14_s0009_records_1920_1952
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 1920).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_1920_1952 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 1920).take 32, section14RecordValid section14Catalog 9 r := by sorry
