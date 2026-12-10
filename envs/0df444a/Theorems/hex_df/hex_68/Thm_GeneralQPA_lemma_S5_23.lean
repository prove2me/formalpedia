-- Prove2me | Theorems.hex_df.hex_68.Thm_GeneralQPA_lemma_S5_23
-- name    : GeneralQPA.lemma_S5_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:01.306189+00:00
-- url     : https://prove2.me/theorems/df68f73f-b1af-5808-a35c-9a43d94ebee5
-- title:
--   Lemma S5.23 — existence of lowest and highest weight gWTs
-- statement:
--   If a generalized Young diagram $[\lambda]_g$ admits a generalized Weyl tableau $\{w\}\vdash_d[\lambda]_g$, then it admits a lowest weight gWT $\{lw\}_g$ and a highest weight gWT $\{hw\}_g$ (not necessarily distinct): gWTs with $\{lw\}_g(i,j)\le\{w\}_g(i,j)\le\{hw\}_g(i,j)$ for every gWT $\{w\}_g$ and every box $(i,j)$.
--
--   Differences from the source:
--   - encoding: symbols 1, …, d and constraint bounds in {1, …, d} → symbols Fin d (0-based) and ℤ-valued bounds restricted to {0, …, d − 1}; reason: a relabelling
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S5.23, p. 51 (PDF 67)

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S5.23, PDF 67. If a gYD admits a gWT, it has (not necessarily distinct) lowest and
highest weight gWTs. -/
theorem lemma_S5_23 {d : ℕ} (Λ : Finset Box) (h : ∃ w : Λ → Fin d, IsGWT Λ w) :
    (∃ lw : Λ → Fin d, IsLowestGWT Λ lw) ∧ ∃ hw : Λ → Fin d, IsHighestGWT Λ hw := by sorry

end GeneralQPA
