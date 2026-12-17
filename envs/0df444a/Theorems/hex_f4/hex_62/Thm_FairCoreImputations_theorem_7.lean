-- Prove2me | Theorems.hex_f4.hex_62.Thm_FairCoreImputations_theorem_7
-- name    : FairCoreImputations.theorem_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:43:22.895612+00:00
-- url     : https://prove2.me/theorems/f4623b98-7797-5510-8599-efa318b551f0
-- title:
--   Theorem 7 — a component of H0 is fundamental iff all its vertices are essential
-- statement:
--   A component of $H_0=(U,V,T_0)$ (isolated vertices included) is fundamental if and only if all its vertices are essential.
--
--   Differences from the source:
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 7, p. 27 (PDF 28)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 7,
p. 27 (PDF 28): a component of `H₀` is fundamental if and only if all its vertices are
essential.

**Formalization Note.** Every component of `H₀ = (U, V, T₀)` (isolated vertices included) is
the component `h0Component a x` of any of its vertices `x`. -/
theorem theorem_7 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (x : U ⊕ V) :
    IsFundamentalComponent a (h0Component a x) ↔ ∀ y ∈ h0Component a x, IsEssential a y := by sorry

end FairCoreImputations
