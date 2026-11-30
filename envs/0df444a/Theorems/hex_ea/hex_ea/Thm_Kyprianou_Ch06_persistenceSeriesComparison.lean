-- Prove2me | Theorems.hex_ea.hex_ea.Thm_Kyprianou_Ch06_persistenceSeriesComparison
-- name    : Kyprianou.Ch06.persistenceSeriesComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:39:50.398736+00:00
-- url     : https://prove2.me/theorems/eaea6c6e-4bd9-5bc1-9377-38ae58d34ab9
-- title:
--   Exponential persistence and logarithmic series bounds
-- statement:
--   Uniformly vanishing geometric persistence implies uniform divergence of its nonnegative logarithmic series; a positive lower bound gives uniform finiteness.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
open Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem persistenceSeriesComparison (F T : Real → ENNReal) (b : Real → Real)
    (hF : ∀ h, 0<h → F h=ENNReal.ofReal (b h))
    (hT : ∀ h, 0<h → (T h).toReal=Real.exp (-b h))
    (hfin : ∀ h, T h≤1) :
    ((∀ e : Real, 0<e → ∃ δ : Real, 0<δ ∧
        ∀ h, 0<h → h<δ → T h≤ENNReal.ofReal e) →
      ∀ M : ENNReal, M<⊤ → ∃ δ : Real, 0<δ ∧
        ∀ h, 0<h → h<δ → M≤F h) ∧
    ((∃ c : ENNReal, 0<c ∧ c<⊤ ∧ ∃ δ : Real, 0<δ ∧
        ∀ h, 0<h → h<δ → c≤T h) →
      ∃ C : ENNReal, C<⊤ ∧ ∃ δ : Real, 0<δ ∧
        ∀ h, 0<h → h<δ → F h≤C) := by
  sorry
end Kyprianou.Ch06
