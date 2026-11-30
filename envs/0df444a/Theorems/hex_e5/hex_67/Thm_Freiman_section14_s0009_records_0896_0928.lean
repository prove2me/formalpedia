-- Prove2me | Theorems.hex_e5.hex_67.Thm_Freiman_section14_s0009_records_0896_0928
-- name    : Freiman.section14_s0009_records_0896_0928
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T20:18:39.567902+00:00
-- url     : https://prove2.me/theorems/e5674a87-7e61-42f4-ada6-e2f209910944
-- title:
--   Freiman.section14_s0009_records_0896_0928
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 896).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_0896_0928 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 896).take 32, section14RecordValid section14Catalog 9 r := by sorry
