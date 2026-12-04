-- Prove2me | Theorems.hex_ea.hex_61.Thm_CatalanHashing_Dynamic_graveyard_logical_scans
-- name    : CatalanHashing.Dynamic.graveyard_logical_scans
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T11:06:01.314654+00:00
-- url     : https://prove2.me/theorems/ea613cc7-6364-5273-9add-eb6c87c14021
-- title:
--   Graveyard dictionary on logical static and auxiliary arrays with forward scan bounds
-- statement:
--   Construct the graveyard decision-tree dictionary on a logical static table of $GS$ cells and four auxiliary arrays of $G$ cells each, with $G$ a power of two. Fix $\delta>0$ and choose uniform space and scan constants, including a rebuild constant $L\ge4096$. For $\varepsilon N>L$, put $T=\lceil\varepsilon N/L\rceil$. The implementation is given dimensions with $64T\le G\le128T$, $S\ge1$, $G(S+4)\le N$, and sufficient static slack to fit every valid live set at load at most $1-\varepsilon/2$.
--
--   For each valid oblivious trace, require measurable footprint events, almost-sure correctness, and bounded global state. In a window $I$ with total ordinary update volume at most $G/64$, cover each operation's touched slots by a static forward scan of length $a_i$ and auxiliary forward scans of length $u_i$ from its common home group, almost surely. Show, in amortized expectation,
--
--   $$\mathbb E\sum_{i\in I}\big[(a_i+1)+\lceil1/\varepsilon\rceil(u_i+1)\big]\le A\sum_{i\in I} b_i.$$
--
--   This is the logical implementation and length analysis underlying Lemmas 8.1–8.3 for the parent’s deterministic window schedule. It includes deletions, including queries for deleted or reinserted keys, and correct state across rebuilds. The parent constructs admissible dimensions, places the logical slots in the physical array, and transfers correctness and scan charges through the resulting address map.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§8.1–8.2, Interleaving and Space, Lemmas 8.1–8.3. https://arxiv.org/html/2611.05235v1#S8

import Definitions.hex_f7.hex_fe.Def_CatalanHashing_Dynamic_BufferRows

open MeasureTheory
open scoped NNReal ENNReal

namespace CatalanHashing.Dynamic

open BufferedRows

/-- Logical scan and correctness obligations for the graveyard table. -/
theorem graveyard_logical_scans :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg : ℕ, 4096 ≤ L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1/2 → (L : ℝ) < ε*N →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
      ∀ G S : ℕ, (∃ k : ℕ, G = 2^k) → 0 < S →
        64 * ⌈ε*N/L⌉₊ ≤ G → G ≤ 128 * ⌈ε*N/L⌉₊ →
        slots G S ≤ N → (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ) →
        ∃ D : Dictionary (slots G S) w (b+2), D.GlobalBounded (globalAllowance N cg) ∧
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ i : Fin σ.length, ∀ B : Finset (Fin (slots G S)),
              MeasurableSet {ω | touchedAt D σ ω i = B}) ∧
            (∀ᵐ ω ∂(omegaMeasure w), D.Correct σ ω) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε*N/L⌉₊ σ e
              64 * (∑ i ∈ I, σ[i].rebuildWords) ≤ G →
              ∃ a u : Fin σ.length → Omega w → ℕ,
                (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I, ∃ t < G*S,
                  Covered G S t (a i ω) (u i ω) (touchedAt D σ ω i)) ∧
                (∫⁻ ω, ∑ i ∈ I,
                  (((a i ω + 1 + ⌈1 / ε⌉₊ * (u i ω + 1) : ℕ)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                  (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by sorry

end CatalanHashing.Dynamic
