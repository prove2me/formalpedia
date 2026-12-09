-- Prove2me | Theorems.hex_ef.hex_40.Thm_Kyprianou_Ch10_Levy_probe_n0_kls_markPiSystem
-- name    : Kyprianou.Ch10.Levy.probe_n0_kls_markPiSystem
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:23:00.838398+00:00
-- url     : https://prove2.me/theorems/ef40eb69-0408-55b3-af74-94a81f9fd8f1
-- title:
--   Probe: markPiSystem resolves from the N0 mirror Def in the KLS environment
-- statement:
--   Diagnostic probe (not a mathematical result). This trivial theorem exists only to test that the constant LevyStochCalc.Poisson.markPiSystem, defined by the KLS-side atomicity mirror definition, resolves in a file that also imports the KLS Poisson random measure definition, and that the pi-system statement about it elaborates there.
-- source:
--   Ch10 Build 10 Phase 1 step N0 import-compatibility probe (Block D probe method).

import Definitions.hex_02.hex_9b.Def_Kyprianou_Ch10_LevyStochCalc_Poisson_Atomic_KLS
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

theorem Kyprianou.Ch10.Levy.probe_n0_kls_markPiSystem :
    IsPiSystem (LevyStochCalc.Poisson.markPiSystem ℝ) := by sorry
