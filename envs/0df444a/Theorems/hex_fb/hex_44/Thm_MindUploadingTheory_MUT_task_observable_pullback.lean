-- Prove2me | Theorems.hex_fb.hex_44.Thm_MindUploadingTheory_MUT_task_observable_pullback
-- name    : MindUploadingTheory.MUT_task_observable_pullback
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:39:29.78368+00:00
-- url     : https://prove2.me/theorems/fb44f619-1f45-547e-acf4-b8f958f018da
-- title:
--   B26-S1 — Later task observations have exact input-time representatives
-- statement:
--   Every downstream expectation equals the expectation of its pulled-back observable on the input, for all operators X. This moves the preservation requirement from a later experiment to the time when the two systems are produced.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B26 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . Selected specification: all input density matrices, finitely many downstream task channels, and sharp effective input observables (2026-12-02).

import Definitions.hex_e2.hex_3d.Def_MUT_TaskBroadcasting
open scoped BigOperators Matrix ComplexOrder

namespace MindUploadingTheory
theorem MUT_task_observable_pullback {I : Type} [Fintype I] [DecidableEq I]
    (N : WildeQIT.QChannel I I) (M X : Matrix I I ℂ) :
    MUT_expectation M (N.apply X) = MUT_expectation (MUT_pullback N M) X := by sorry
end MindUploadingTheory
