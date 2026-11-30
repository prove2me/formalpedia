-- Prove2me | Theorems.hex_f7.hex_c2.Thm_Freiman_workReverse20260919_s0001_records_3200_3232
-- name    : Freiman.workReverse20260919_s0001_records_3200_3232
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T03:04:08.279181+00:00
-- url     : https://prove2.me/theorems/f7c23d23-b847-48fd-b414-89b8e1b2bd08
-- title:
--   Freiman.workReverse20260919_s0001_records_3200_3232
-- statement:
--   Each selected original record is checked with an explicit original assignment, exact premise bounds, branch conditions and rectangle. The separately stated numerical witness hypothesis supplies precisely the missing numerical conjunct. All records in the indicated filtered catalogue slice are included.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (1 ∈ r.states))).drop 3200).take 32, section14RecordValid section14Catalog 1 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0001_records_3200_3232 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (1 ∈ r.states))).drop 3200).take 32, section14RecordValid section14Catalog 1 r := by sorry
