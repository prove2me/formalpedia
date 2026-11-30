-- Prove2me | Theorems.hex_fc.hex_98.Thm_Freiman_section14_s0012_records_0128_0160
-- name    : Freiman.section14_s0012_records_0128_0160
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T04:16:52.564703+00:00
-- url     : https://prove2.me/theorems/fc9880c8-9386-44b7-961b-0a0fab2ea9ec
-- title:
--   Freiman.section14_s0012_records_0128_0160
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (12 ∈ r.states))).drop 128).take 32, section14RecordValid section14Catalog 12 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_records_0128_0160 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (12 ∈ r.states))).drop 128).take 32, section14RecordValid section14Catalog 12 r := by sorry
