-- Prove2me | Theorems.hex_ff.hex_c9.Thm_FactoredSpaceModels_history_isLeast
-- name    : FactoredSpaceModels.history_isLeast
-- status  : Proved
-- author  : @holgerdell
-- created : 2026-12-08T14:48:38.337746+00:00
-- url     : https://prove2.me/theorems/ffc9141d-41a3-5f99-9269-b68b87f3fa36
-- title:
--   Lemma 4.7 — History is the least generating set
-- statement:
--   For a factored space $\Omega=\prod_{i\in I}\Omega_i$, let $X\colon\Omega\to\mathrm{Val}(X)$ and let $C\subseteq\Omega$. Then $\mathcal H(X\mid C)$ is the unique minimal set under inclusion that generates $X$ given $C$.
-- source:
--   https://arxiv.org/html/2412.02579v2#S4.Thmtheorem7

import Definitions.hex_bc.hex_26.Def_FactoredSpaceModels_Core

open FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : FactoredSpaceModels.FactoredSpace I}

theorem FactoredSpaceModels.history_isLeast {α : Type*} (X : Ω → α)
    (C : Set Ω) :
    IsLeast {J : Finset I | Generates J X C} (ℋ X C) := by sorry
