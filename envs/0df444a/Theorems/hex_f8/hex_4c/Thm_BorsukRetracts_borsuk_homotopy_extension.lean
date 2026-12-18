-- Prove2me | Theorems.hex_f8.hex_4c.Thm_BorsukRetracts_borsuk_homotopy_extension
-- name    : BorsukRetracts.borsuk_homotopy_extension
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:24:47.560554+00:00
-- url     : https://prove2.me/theorems/f84ca6fb-52af-5976-8d24-539c275d4dcd
-- title:
--   Borsuk's Homotopy Extension Theorem
-- statement:
--   Let $X$ be a metrizable space, $A \subseteq X$ a closed subset, and $Y$ an $\mathrm{ANE}(\mathfrak{M})$ space. Any continuous map $f_0 : C(X, Y)$ together with a homotopy $H : C(A \times [0,1], Y)$ satisfying $H(a, 0) = f_0(a)$ for $a \in A$ extends to a homotopy $H' : C(X \times [0,1], Y)$ satisfying $H'(x, 0) = f_0(x)$ on $X$ and $H'|_A = H$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Homotopy.Basic
universe u v

namespace BorsukRetracts
theorem borsuk_homotopy_extension
    {X : Type u} [TopologicalSpace X] (hX : ClassMetrizable X)
    {Y : Type v} [TopologicalSpace Y] (hY : IsANE ClassMetrizable.{u} Y)
    {A : Set X} (hA : IsClosed A)
    (f₀ : C(X, Y))
    (H : C(A × Set.Icc (0 : ℝ) 1, Y))
    (hH₀ : ∀ a : A, H (a, ⟨0, by norm_num⟩) = f₀ a) :
    ∃ H' : C(X × Set.Icc (0 : ℝ) 1, Y),
      (∀ x : X, H' (x, ⟨0, by norm_num⟩) = f₀ x) ∧
      (∀ (a : A) (t : Set.Icc (0 : ℝ) 1), H' (a.1, t) = H (a, t)) := by
  sorry
end BorsukRetracts
