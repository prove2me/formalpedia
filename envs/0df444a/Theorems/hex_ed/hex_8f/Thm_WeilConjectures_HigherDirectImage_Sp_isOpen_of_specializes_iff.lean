-- Prove2me | Theorems.hex_ed.hex_8f.Thm_WeilConjectures_HigherDirectImage_Sp_isOpen_of_specializes_iff
-- name    : WeilConjectures.HigherDirectImage.Sp.isOpen_of_specializes_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:34.512807+00:00
-- url     : https://prove2.me/theorems/ed8f1396-a5b3-5ff7-b859-ea6a23e78454
-- title:
--   A subset of a noetherian quasi-sober space stable under specialization and generization is open
-- statement:
--   Let $X$ be a noetherian quasi-sober topological space and $E\subseteq X$ such that for every specialization $x\rightsquigarrow y$, $x\in E\iff y\in E$. Then $E$ is open.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TopologicalSpace
variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]

theorem WeilConjectures.HigherDirectImage.Sp.isOpen_of_specializes_iff (E : Set X) (hE : ∀ x y : X, x ⤳ y → (x ∈ E ↔ y ∈ E)) :
    IsOpen E := by sorry
