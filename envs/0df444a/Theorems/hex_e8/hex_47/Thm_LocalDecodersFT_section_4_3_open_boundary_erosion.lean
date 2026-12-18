-- Prove2me | Theorems.hex_e8.hex_47.Thm_LocalDecodersFT_section_4_3_open_boundary_erosion
-- name    : LocalDecodersFT.section_4_3_open_boundary_erosion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:51.348937+00:00
-- url     : https://prove2.me/theorems/e8476fcd-189f-5267-9a6a-aa8b11cbf6b5
-- title:
--   Section 4.3 — open-boundary repetition decoder: linear erosion for clusters of width $\le cL$
-- statement:
--   Consider the open-boundary repetition-code decoder on a chain of $L$ qubits with clock period $q\ge2$, performing a splitting step every $q_s$ steps, where $q_s>2q$ and $\frac1q+\frac2{q_s}<1$. There are constants $c>0$, $a\ge1$, $b\ge1$ such that, for every $L$, both erosion properties hold for all clusters of width at most $cL$:
--   1. **linear defect erosion**: if the initial errors on the chain lie in $B_r(x)$ with $r\ge1$ and $2r\le cL$, then all defects are gone by some time $t\le ar$, and corrections and syndromes stay in $B_{ar}(x)$;
--   2. **linear message erosion**: if, from a configuration at time $t_0$, syndromes stay trivial and $\operatorname{supp}m(t_0)\subseteq B_r(x_0)$ with $r\ge1$ and $2r\le cL$, then messages vanish from $t_0+br$ on and stay in $B_{br}(x_0)$.
--
--   This result underlies the open-boundary cases of Theorem 6.1.
--
--   Differences from the source:
--   - reading: chain of the open repetition code (not drawn) → qubits 1, …, L, checks Z_x Z_{x+1} at x = 1, …, L−1, messages on the check sites, centre ⌊L/2⌋; reason: the paper's description in Section 4.3 and footnote 26
--   - reading: clusters of width W ≤ cL → errors in a ball B_r(x) with r ≥ 1 and 2r ≤ cL; reason: a ball of radius r has width 2r; any set of width W lies in a ball of radius W around one of its points, so c changes by a constant factor
--   - generalization: message erosion along runs of the decoder → for every valid configuration at time t₀ (errors, corrections and messages vanishing off the chain); reason: covers the runs from the default configuration
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Section 4.3, p. 32-33

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

namespace LocalDecodersFT

/-- Open-boundary erosion for the repetition code (arXiv:2609.11457v2, Section 4.3,
pp. 32-33; unnumbered). For clock period `q ≥ 2` and splitting period `q_s` with `q_s > 2q` and
`1/q + 2/q_s < 1`, there are constants `c > 0`, `a ≥ 1`, `b ≥ 1` such that, for every chain
length `L`, both erosion properties hold for all clusters of width at most `c L` for the
open-boundary decoder (splitting step every `q_s` steps):
1. linear defect erosion (Definition 3.3) for every initial error configuration on the chain
   supported in `B_r(x)` with `r ≥ 1` and `2r ≤ c L`, run from the default configuration;
2. linear message erosion (Definition 3.4) for every time `t₀`, every valid configuration at
   `t₀` whose syndrome stays trivial from `t₀` on and whose message support lies in `B_r(x₀)`
   with `r ≥ 1`, `2r ≤ c L`. -/
theorem section_4_3_open_boundary_erosion (q qs : ℕ) (hq : 2 ≤ q) (hqs : 2 * q < qs)
    (hrate : 1 / (q : ℝ) + 2 / qs < 1) :
    ∃ c a b : ℝ, 0 < c ∧ 1 ≤ a ∧ 1 ≤ b ∧ ∀ L : ℕ,
      (∀ (r : ℝ), 1 ≤ r → 2 * r ≤ c * L → ∀ (x : ℤ) (E : Finset ℤ),
        (∀ y ∈ E, IsQubitSite L y ∧ (|y - x| : ℝ) ≤ r) →
        (∃ t : ℕ, (t : ℝ) ≤ a * r ∧
          ∀ y, (repOpenRunFrom L q qs (RepState.init (finIndicator E)) 0 t).openS L y = 0) ∧
        ∀ t : ℕ, ∀ y : ℤ,
          ((repOpenRunFrom L q qs (RepState.init (finIndicator E)) 0 t).e y ≠ 0 →
            (|y - x| : ℝ) ≤ a * r) ∧
          ((repOpenRunFrom L q qs (RepState.init (finIndicator E)) 0 t).openS L y ≠ 0 →
            (|y - x| : ℝ) ≤ a * r)) ∧
      (∀ (t0 : ℕ) (r : ℝ), 1 ≤ r → 2 * r ≤ c * L → ∀ (x0 : ℤ) (st : RepState),
        st.OpenValid L →
        (∀ t, t0 ≤ t → ∀ y, (repOpenRunFrom L q qs st t0 t).openS L y = 0) →
        (∀ y, st.m y = true → (|y - x0| : ℝ) ≤ r) →
        (∀ t : ℕ, (t0 : ℝ) + b * r ≤ t → ∀ y, (repOpenRunFrom L q qs st t0 t).m y = false) ∧
        ∀ t, t0 ≤ t → ∀ y, (repOpenRunFrom L q qs st t0 t).m y = true →
          (|y - x0| : ℝ) ≤ b * r) := by sorry

end LocalDecodersFT
