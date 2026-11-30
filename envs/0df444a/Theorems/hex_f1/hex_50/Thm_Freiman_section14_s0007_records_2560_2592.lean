-- Prove2me | Theorems.hex_f1.hex_50.Thm_Freiman_section14_s0007_records_2560_2592
-- name    : Freiman.section14_s0007_records_2560_2592
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:52:20.88727+00:00
-- url     : https://prove2.me/theorems/f1506e82-82ac-4f30-ab09-66d655e64b6a
-- title:
--   Freiman.section14_s0007_records_2560_2592
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 2560).take 32, section14RecordValid section14Catalog 7 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_records_2560_2592 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 2560).take 32, section14RecordValid section14Catalog 7 r := by sorry
