-- Prove2me | Theorems.hex_e3.hex_14.Thm_NodeStableProj_Main_prog_param_stage
-- name    : NodeStableProj.Main.prog_param_stage
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:39.9678+00:00
-- url     : https://prove2.me/theorems/e314683e-012f-5bb9-9fb4-410f9c992b41
-- title:
--   Release program: degree bound, privacy parameter and input header are written within 100 steps
-- statement:
--   Let `P` contain the preamble blocks, `D ≥ 1`, `N ≥ 1`, `ε > 0`, `0 < δ < 1`, real registers satisfying `Rg ε δ` and pointers satisfying `PgA D n m N`. Starting at position 140 with real input memory `[ε, δ]`, integer memory `I` and tape cursor `cur`, within 100 steps the machine reaches position 238 with all registers and pointers zero, real memory holding `ε̃ = epsT D ε δ N` in cell 0, cursor unchanged, and integer memory equal to `I` except that cell `4+N+2m` is 0, cell 2 is `N`, cell 3 is `m` and cell 1 is the degree bound `dHat D ε δ N`.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_5a.hex_84.Def_NodeStableProj_Main_ReleaseProgWrap

open MeasureTheory SmaleNinth NodeStableProj.Release
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE
open NodeStableProj.ReleaseProg5

namespace NodeStableProj.Main

theorem prog_param_stage {P : Program} {t : ℕ → unitInterval} {cur : ℕ}
    (hP : Parts P) (D n m N : ℕ) (hD : 1 ≤ D) (hN : 1 ≤ N) (ε δ : ℝ) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (R : ℕ → ℝ) (g1 : Rg ε δ R) (Pt : ℕ → ℤ) (g : PgA D n m N Pt)
    (I : ℤ → ℤ) :
    To P t 100 (mk 140 R Pt (M2 ε δ) I cur) (fun st => ∃ I', st =
        mk 238 (fun _ => 0) (fun _ => 0) (M0f (epsT D ε δ N)) I' cur ∧
        I' = Function.update (Function.update (Function.update (Function.update I
          (4 + N + 2 * m) 0) 2 N) 3 m) 1 (dHat D ε δ N)) := by sorry

end NodeStableProj.Main
