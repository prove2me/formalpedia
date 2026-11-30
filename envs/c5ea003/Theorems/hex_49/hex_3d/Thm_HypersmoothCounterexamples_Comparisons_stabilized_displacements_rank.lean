-- Prove2me | Theorems.hex_49.hex_3d.Thm_HypersmoothCounterexamples_Comparisons_stabilized_displacements_rank
-- name    : HypersmoothCounterexamples.Comparisons.stabilized_displacements_rank
-- status  : Open
-- author  : @username
-- created : 2026-11-27T15:04:28.01381+00:00
-- url     : https://prove2.me/theorems/493db22f-d393-4417-aff7-cf484d9b0297
-- title:
--   Lemma 5.5 — Rank and sign constraints on stabilized displacements
-- statement:
--   Consider a Borel reduction from the independent-slide tester $A_k$ to the $D$-dimensional common-future shift, with displacement columns and finite tests obtained by stabilization.
--
--   If $f$ is a reduction to $S_D(A)$, then the stabilized matrix $T$ has
--   column rank $k$ and $T\mathbb R^k\cap\mathbb R^D_{\ge0}=\{0\}$,
--   provided the nonnegative choices of Lemma 5.3 are
--   included when prescribing the sizes. In particular $k\le D-1$.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Lemma 5.5 (cmp:span), TeX line 567

import Definitions.hex_50.hex_05.Def_QuadrantSlides20261127
set_option autoImplicit false
universe u
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.stabilized_displacements_rank (k D : ℕ) (hk : 1 ≤ k)
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (f : TesterSpace k → Quadrant D → A) (hf : Measurable f)
    (hReduces : ∀ x y, TesterRel k x y ↔ ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hCode : Measurable code) (hInjective : Function.Injective code)
    (b Q K : ℕ → ℕ) (hBounds : slideBounds b K) (hChoices : nonnegativeChoicesFit D k K)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D)
    (hStabilized : SlideStabilization f code b Q I head N a a') :
    let T := slideMatrix a a'
    Function.Injective (slideMatReal T) ∧
      (∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) ∧
      k ≤ D - 1 := by sorry
