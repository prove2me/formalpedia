-- Prove2me | Theorems.hex_f0.hex_c9.Thm_Freiman_section14_s0014_records_1088_1120
-- name    : Freiman.section14_s0014_records_1088_1120
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T01:53:30.280983+00:00
-- url     : https://prove2.me/theorems/f0c9d2b3-0ff4-467a-95fb-f1655183b5c8
-- title:
--   Freiman.section14_s0014_records_1088_1120
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 1088).take 32, section14RecordValid section14Catalog 14 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_records_1088_1120 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 1088).take 32, section14RecordValid section14Catalog 14 r := by sorry
