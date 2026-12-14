-- Prove2me | Theorems.hex_e7.hex_d7.Thm_AirrOpenFranklFrontier_frankl_pair_case
-- name    : AirrOpenFranklFrontier.frankl_pair_case
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-14T06:21:37.275013+00:00
-- url     : https://prove2.me/theorems/e7d72edb-4d95-5b65-9486-8ff822766750
-- title:
--   Frankl's Bound for Families Containing a 2-Element Set
-- statement:
--   Open warm-up: prove that if $\{i, j\} \in \mathcal{F}$, then either $i$ or $j$ has frequency $\ge |\mathcal{F}|/2$.
--
--   **Formalization Note** Open community challenge (`Open` on Prove2Me) for AIRR.SCIENCE record `ARR-2026-4Z5PJW5A438FPRNP` (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE Open-Frontier extension of ARR-2026-4Z5PJW5A438FPRNP, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/

import Definitions.hex_ac.hex_e8.Def_AirrOpenFranklFrontier

open AirrOpenFranklFrontier

theorem AirrOpenFranklFrontier.frankl_pair_case {n : Nat} (F : UCFamily n) (i j : Fin n)
    (hpair : ∃ P ∈ F.sets, isPairSet i j P) :
    F.sets.length ≤ 2 * freq F i ∨ F.sets.length ≤ 2 * freq F j := by sorry
