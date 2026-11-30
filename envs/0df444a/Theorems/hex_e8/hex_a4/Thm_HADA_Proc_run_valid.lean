-- Prove2me | Theorems.hex_e8.hex_a4.Thm_HADA_Proc_run_valid
-- name    : HADA.Proc.run_valid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:44:44.075491+00:00
-- url     : https://prove2.me/theorems/e8a4ebd4-7809-5bb6-abd6-f662e79c45db
-- title:
--   A run of an interactive process produces a valid history
-- statement:
--   For a process with controller $\mathrm{next}$ and responses $\mathrm{resp}$, the history produced by a run with fuel $F$ has length at most $F$, every step was chosen by the controller, and the run stops before the fuel is exhausted only when the controller stops.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Algorithms 1–2, pp.13–14 (the mechanism as an interaction)

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- A run produces a valid history. -/
theorem Proc.run_valid {C : Type} {M : ℕ} (P : Proc C M) (ω : C → Fin M → ℤ) (F : ℕ) :
    P.Valid F (P.run ω F) := by sorry

end HADA
