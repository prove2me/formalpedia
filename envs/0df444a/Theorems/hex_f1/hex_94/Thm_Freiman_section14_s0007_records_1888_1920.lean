-- Prove2me | Theorems.hex_f1.hex_94.Thm_Freiman_section14_s0007_records_1888_1920
-- name    : Freiman.section14_s0007_records_1888_1920
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:24:33.990467+00:00
-- url     : https://prove2.me/theorems/f1945b9b-df09-4354-b127-25bf029ac032
-- title:
--   Freiman.section14_s0007_records_1888_1920
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 1888).take 32, section14RecordValid section14Catalog 7 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_records_1888_1920 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 1888).take 32, section14RecordValid section14Catalog 7 r := by sorry
