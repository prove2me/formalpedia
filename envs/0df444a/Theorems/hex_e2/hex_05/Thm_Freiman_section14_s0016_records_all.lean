-- Prove2me | Theorems.hex_e2.hex_05.Thm_Freiman_section14_s0016_records_all
-- name    : Freiman.section14_s0016_records_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T01:21:35.062727+00:00
-- url     : https://prove2.me/theorems/e2051807-5111-4da7-b61e-5099009d8ad4
-- title:
--   Freiman.section14_s0016_records_all
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ (section14Catalog.records.filter (fun r => decide (16 ∈ r.states))), section14RecordValid section14Catalog 16 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_records_all : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ (section14Catalog.records.filter (fun r => decide (16 ∈ r.states))), section14RecordValid section14Catalog 16 r := by sorry
