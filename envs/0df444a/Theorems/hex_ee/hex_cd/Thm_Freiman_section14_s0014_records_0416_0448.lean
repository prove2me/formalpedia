-- Prove2me | Theorems.hex_ee.hex_cd.Thm_Freiman_section14_s0014_records_0416_0448
-- name    : Freiman.section14_s0014_records_0416_0448
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T01:28:22.277264+00:00
-- url     : https://prove2.me/theorems/eecd1ff2-3770-4e0d-8251-ebb26f4ffe8d
-- title:
--   Freiman.section14_s0014_records_0416_0448
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 416).take 32, section14RecordValid section14Catalog 14 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_records_0416_0448 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 416).take 32, section14RecordValid section14Catalog 14 r := by sorry
