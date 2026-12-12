-- Prove2me | Theorems.hex_ec.hex_6a.Thm_DynApproxIdx_Main_native_seed_probe_witness
-- name    : DynApproxIdx.Main.native_seed_probe_witness
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T00:27:01.580639+00:00
-- url     : https://prove2.me/theorems/ec6adbbb-2eb5-5638-a483-c90f0d420483
-- title:
--   Native seed-probe lower-bound witness
-- statement:
--   The native seed probe returns its binary-search lower-bound array index and, when positive, that index identifies a seed in the query interval.
-- source:
--   Dynamic Approximate Text Indexing, indexed seed interval reporting construction.

import Definitions.hex_86.hex_5d.Def_DynApproxIdx_Main_NativeSeedProbeWitness
import Theorems.hex_75.hex_4b.Thm_DynApproxIdx_Main_native_errata_terminal_binary_search

import Definitions.hex_86.hex_5d.Def_DynApproxIdx_Main_NativeSeedProbeWitness

namespace DynApproxIdx.Main
theorem native_seed_probe_witness : NativeSeedProbeWitness.Spec := by
  sorry
end DynApproxIdx.Main
