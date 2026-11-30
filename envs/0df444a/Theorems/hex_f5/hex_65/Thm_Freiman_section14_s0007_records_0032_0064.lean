-- Prove2me | Theorems.hex_f5.hex_65.Thm_Freiman_section14_s0007_records_0032_0064
-- name    : Freiman.section14_s0007_records_0032_0064
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T09:12:58.66824+00:00
-- url     : https://prove2.me/theorems/f565db95-e2a3-4823-b2d7-ef654a90e55f
-- title:
--   Freiman.section14_s0007_records_0032_0064
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 32).take 32, section14RecordValid section14Catalog 7 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_records_0032_0064 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 32).take 32, section14RecordValid section14Catalog 7 r := by sorry
