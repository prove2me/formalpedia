-- Prove2me | Theorems.hex_db.hex_73.Thm_LocalDecodersFT_section_5_3_open_boundary_erosion
-- name    : LocalDecodersFT.section_5_3_open_boundary_erosion
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:43.419509+00:00
-- url     : https://prove2.me/theorems/db735817-3134-5518-b807-bfb600980c03
-- title:
--   Section 5.3 — open-boundary (surface-code) decoder: linear cluster erosion and linear message erosion for clusters of diameter $\le cL$
-- statement:
--   Consider the open-boundary toric-code decoder on the $L\times L$ surface-code patch. Defects of the decoded sector condense at the $\pm x$ boundaries, a splitting step about the vertical cut $x=\lfloor L/2\rfloor$ occurs every $q_s$ steps, defects move only when $t\equiv0\pmod q$, and messages grow except when $t\equiv q-1\pmod q$. For $q$ and $q_s$ sufficiently large, there are constants $c>0$, $\lambda\ge1$ and $b\ge1$ such that, for every $L$, every cluster of diameter at most $cL$ satisfies linear cluster erosion, and linear message erosion holds for message supports of diameter at most $cL$. Precisely:
--   1. (cluster erosion) for initial errors on the patch supported in $B_r(x)$ with $r\ge1$ and $2r\le cL$, run from the default configuration, syndromes and messages are non-trivial only inside $B_{\lambda r}(x)\times[0,\lambda r]$, and corrections are supported in $B_{\lambda r}(x)$ and are constant from time $\lambda r$ on;
--   2. (message erosion) for every time $t_0$ and every configuration of the patch at $t_0$ whose syndrome is trivial at all times $t\ge t_0$ and whose message support lies in $B_r(x_0)$ with $r\ge1$ and $2r\le cL$, the message support is empty for $t\ge t_0+br$ and contained in $B_{br}(x_0)$ for $t\ge t_0$.
--
--   Linear defect erosion with constant $\lambda+1$ is contained in clause 1.
--
--   This result underlies the surface-code case of Theorem 6.1.
--
--   Differences from the source:
--   - reading: the surface-code patch (not drawn) → the unrotated L × L patch: checks [1, L−1] × [1, L], horizontal qubits [1, L]², vertical qubits [1, L−1] × [2, L], condensing at x = 0 and x = L; reason: footnote 11 (p. 6): unrotated surface codes throughout; Section 5.3: condensing at ±x
--   - reading: q and q_s sufficiently large → ∃ q₀, ∀ q ≥ q₀, ∃ q_{s,0}, ∀ q_s ≥ q_{s,0}; reason: the printed conditions (q−1)/q + 2/q_s < 1 and 2/q_s < v̄ are met for q_s large given q
--   - reading: clusters of diameter at most cL → errors in a ball B_r(x) with r ≥ 1 and 2r ≤ cL; reason: a set of diameter W lies in a ball of radius W around one of its points, so c changes by a constant factor
--   - generalization: linear message erosion along runs of the decoder → for every valid patch configuration at time t₀ (errors, corrections and messages vanishing off the patch); reason: covers the runs from the default configuration, as in Section 4.3
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Section 5.3, p. 45-46

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

/-- Open-boundary erosion for the surface code (arXiv:2609.11457v2, Section 5.3, pp. 45-46;
unnumbered). For clock period `q` and splitting period `q_s` sufficiently large, there are
constants `c > 0`, `λ ≥ 1` and `b ≥ 1` such that for every patch size `L` the open-boundary
(surface-code) decoder satisfies, for clusters of diameter at most `c L`:
1. linear cluster erosion (Definition 3.5): for every initial error configuration on the
   unrotated `L × L` patch supported in `B_r(x)` with `r ≥ 1` and `2r ≤ c L`, run from the default
   configuration, (a) the spacetime region where syndromes and messages may be non-trivial lies in
   `B_{λ r}(x) × [0, λ r]`, and (b) the corrections are supported in `B_{λ r}(x)` at all times and
   constant for `t ≥ λ r`;
2. linear message erosion (Definition 3.4): for every time `t₀` and every valid configuration of
   the patch at `t₀` whose syndrome stays trivial from `t₀` on and whose message support lies in
   `B_r(x₀)` with `r ≥ 1`, `2r ≤ c L`: `supp m(t) = ∅` for `t ≥ t₀ + b r` and
   `supp m(t) ⊆ B_{b r}(x₀)` for `t ≥ t₀`.
Defects move only when `t ≡ 0 (mod q)` and messages grow except when `t ≡ q − 1 (mod q)`. -/
theorem section_5_3_open_boundary_erosion :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∃ qs₀ : ℕ, ∀ qs, qs₀ ≤ qs →
      ∃ c lam b : ℝ, 0 < c ∧ 1 ≤ lam ∧ 1 ≤ b ∧ ∀ L : ℕ,
        (∀ (r : ℝ), 1 ≤ r → 2 * r ≤ c * L →
          ∀ (x : Z2) (Ex Ey : Finset Z2),
            (∀ y ∈ Ex, IsSurfQx L y ∧ (z2dist y x : ℝ) ≤ r) →
            (∀ y ∈ Ey, IsSurfQy L y ∧ (z2dist y x : ℝ) ≤ r) →
            let run := surfRunFrom L q qs (ToricState.init (z2Indicator Ex) (z2Indicator Ey)) 0
            (∀ (t : ℕ) (y : Z2), ((run t).surfS L y ≠ 0 ∨ (run t).anyMsg y) →
                (z2dist y x : ℝ) ≤ lam * r ∧ (t : ℝ) ≤ lam * r) ∧
            (∀ (t : ℕ) (y : Z2), ((run t).ex y ≠ 0 ∨ (run t).ey y ≠ 0) →
                (z2dist y x : ℝ) ≤ lam * r) ∧
            ∀ t t' : ℕ, lam * r ≤ t → t ≤ t' →
              (run t').ex = (run t).ex ∧ (run t').ey = (run t).ey) ∧
        (∀ (t0 : ℕ) (r : ℝ), 1 ≤ r → 2 * r ≤ c * L → ∀ (x0 : Z2) (st : ToricState),
          st.SurfValid L →
          (∀ t, t0 ≤ t → ∀ y, (surfRunFrom L q qs st t0 t).surfS L y = 0) →
          (∀ y, st.anyMsg y → (z2dist y x0 : ℝ) ≤ r) →
          (∀ t : ℕ, (t0 : ℝ) + b * r ≤ t → ∀ y, ¬ (surfRunFrom L q qs st t0 t).anyMsg y) ∧
          ∀ t, t0 ≤ t → ∀ y, (surfRunFrom L q qs st t0 t).anyMsg y →
            (z2dist y x0 : ℝ) ≤ b * r) := by sorry

end LocalDecodersFT
