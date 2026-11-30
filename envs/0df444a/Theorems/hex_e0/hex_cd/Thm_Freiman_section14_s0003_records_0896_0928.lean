-- Prove2me | Theorems.hex_e0.hex_cd.Thm_Freiman_section14_s0003_records_0896_0928
-- name    : Freiman.section14_s0003_records_0896_0928
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T12:42:53.315652+00:00
-- url     : https://prove2.me/theorems/e0cdcdae-8b35-4f79-b391-420d13c41985
-- title:
--   Freiman.section14_s0003_records_0896_0928
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 896).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_0896_0928 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 896).take 32, section14RecordValid section14Catalog 3 r := by sorry
