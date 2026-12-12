-- Prove2me | Theorems.hex_e3.hex_f9.Thm_AlonTarsiOhbaExtremal_foldl_sum_add
-- name    : AlonTarsiOhbaExtremal.foldl_sum_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:46:27.67663+00:00
-- url     : https://prove2.me/theorems/e3f9598b-14f3-5e25-994d-ebd20bc6178b
-- title:
--   Foldl sum add (ARR-2026-041XT6CP8F9NR86C)
-- statement:
--   Formalized theorem `AlonTarsiOhbaExtremal.foldl_sum_add` from **Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi-Ohba Closure for m_1 <= 6** (`ARR-2026-041XT6CP8F9NR86C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L397-L405

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.foldl_sum_add (n : Nat) (f g : Nat → Int) :
    (List.range n).foldl (fun acc x => acc + (f x + g x)) 0
      = (List.range n).foldl (fun acc x => acc + f x) 0
        + (List.range n).foldl (fun acc x => acc + g x) 0 := by sorry
