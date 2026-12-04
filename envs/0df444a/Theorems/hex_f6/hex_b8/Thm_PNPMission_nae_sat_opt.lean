-- Prove2me | Theorems.hex_f6.hex_b8.Thm_PNPMission_nae_sat_opt
-- name    : PNPMission.nae_sat_opt
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:19.121158+00:00
-- url     : https://prove2.me/theorems/f6b8ed90-942a-5a8e-8ea7-ffec05b0836a
-- title:
--   Composition from MAX NAE-3SAT to MAX-E3SAT (3): OPT(Λ(Ξ(Φ))) = 7m + OPT(Φ)
-- statement:
--   If $o$ is the optimum of the MAX NAE-3SAT instance $\Phi$ with $m$ clauses, then $7m+o$ is the optimum of the 3SAT instance $\Lambda(\Xi(\Phi))$, for every choice of signs: $\mathrm{OPT}_\vee(\Lambda(\Xi(\Phi)))=7m+\mathrm{OPT}(\Phi)$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L272, Lemma 14 (Composition from MAX NAE-3SAT to MAX-E3SAT), part (3); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.nae_sat_opt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : NaeOpt Φ o) :
    NaeSatOpt Φ sg (7 * m + o) := by sorry
