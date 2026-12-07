-- Prove2me | Theorems.hex_fc.hex_f2.Thm_Kyprianou_Ch10_Levy_probe_n0_kls_import
-- name    : Kyprianou.Ch10.Levy.probe_n0_kls_import
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:20:21.202874+00:00
-- url     : https://prove2.me/theorems/fcf2df41-e136-5ed8-a364-371094243ee8
-- title:
--   Probe: N0 mirror Def imports together with the KLS PRM Def
-- statement:
--   Diagnostic probe (not a mathematical result). This trivial theorem exists only to test that the KLS-side atomicity mirror definition Def_Kyprianou_Ch10_LevyStochCalc_Poisson_Atomic_KLS and the KLS Poisson random measure definition Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure load together in one file. The corresponding probe for the F000 atomicity module failed with an import-load cascade because both modules declared the same Poisson random measure constants; this probe must publish for the mirror to serve its purpose.
-- source:
--   Ch10 Build 10 Phase 1 step N0 import-compatibility probe (Block D probe method).

import Definitions.hex_02.hex_9b.Def_Kyprianou_Ch10_LevyStochCalc_Poisson_Atomic_KLS
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

theorem Kyprianou.Ch10.Levy.probe_n0_kls_import : True := by sorry
