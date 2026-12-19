-- Prove2me | Theorems.hex_e6.hex_f3.Thm_FiniteEnergyPlane_exists_contDiffOn_compl_eqOn_closedBall_diff
-- name    : FiniteEnergyPlane.exists_contDiffOn_compl_eqOn_closedBall_diff
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:39:59.810122+00:00
-- url     : https://prove2.me/theorems/e6f35f95-0d6c-555e-ab94-9ac268d276bb
-- title:
--   Smooth extension of a map on a punctured closed disk to the punctured plane
-- statement:
--   Let $\Gamma$ be a finite subset of the open unit disk in $\mathbb C$, let $F$ be a real Banach space, and let $f:\mathbb C\to F$ be smooth on $\bar D\setminus\Gamma$, where $\bar D$ is the closed unit disk. Then there is $g:\mathbb C\to F$, smooth on $\mathbb C\setminus\Gamma$, with $g=f$ on $\bar D\setminus\Gamma$.
--
--   Role: lets a punctured disk, and fields along it, be continued past the boundary circle. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: smoothness is `ContDiffOn ℝ ∞`; on $\bar D\setminus\Gamma$ this is smoothness up to the boundary circle, with derivatives within the set. No behaviour of $f$ near $\Gamma$ is assumed.
-- source:
--   Standard (extension of smooth functions)

import Mathlib

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Let `Γ` be a finite subset of the open unit disk and `f` a map into a real Banach space that is
smooth on the closed unit disk minus `Γ`. Then some `g`, smooth on `ℂ \ Γ`, agrees with `f` on the
closed unit disk minus `Γ`. -/
theorem exists_contDiffOn_compl_eqOn_closedBall_diff {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (Γ : Finset ℂ) (hΓ : (Γ : Set ℂ) ⊆ ball 0 1)
    (f : ℂ → F) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1 \ (Γ : Set ℂ))) :
    ∃ g : ℂ → F, ContDiffOn ℝ ∞ g (Γ : Set ℂ)ᶜ ∧ EqOn g f (closedBall 0 1 \ (Γ : Set ℂ)) := by
  sorry

end FiniteEnergyPlane
