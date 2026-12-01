-- Prove2me | Theorems.hex_e7.hex_4c.Thm_PNPMission_exists_extension
-- name    : PNPMission.exists_extension
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-11-30T21:27:49.925333+00:00
-- url     : https://prove2.me/theorems/e74c8a74-609b-52f8-a30c-10c77c1a2402
-- title:
--   Composition lemma (2): every assignment of $\Phi$ extends to $\Xi(\Phi)$ with value $3m+\mathrm{val}(\Phi,\sigma)$
-- statement:
--   For a MAX NAE-3SAT instance $\Phi$ with $m$ clauses, arbitrary signs of the fresh literals and every assignment $\sigma$ of the variables of $\Phi$, there is an assignment $\tau$ of $\Xi(\Phi)$ whose restriction to the variables of $\Phi$ is $\sigma$ and which satisfies exactly $3m+\mathrm{val}(\Phi,\sigma)$ clauses. (The polynomial running time of the extension is not part of this statement.)
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L102, Lemma 4 (Composition), part (2); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics

theorem PNPMission.exists_extension {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ xiVal Φ sg τ = 3 * m + naeVal Φ σ := by sorry
