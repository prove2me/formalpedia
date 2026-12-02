-- Prove2me | Theorems.hex_f6.hex_b7.Thm_UnitaryProducts_PaperProof_thm_comparison
-- name    : UnitaryProducts.PaperProof.thm_comparison
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:02:37.132946+00:00
-- url     : https://prove2.me/theorems/f6b7d1df-1145-5341-b19e-50f363de36e1
-- title:
--   Paper Proof: thm comparison
-- statement:
--   **Theorem 2.2** (`thm:comparison`): Duhamel's formula integrated by parts
--   against a piece family, with every jump included.
--   The generators are regulated, and each piece derivative agrees off a countable
--   set with a regulated representative. The residual identity (2.2) is `hYd`;
--   its interval integrability follows inside the proof from those hypotheses.
--   The integration and telescoping argument is `comparison_with_jumps` in
--   `Evolution/RegulatedComparison.lean`; this head only regroups the correction terms.
--   Separate Hermiticity hypotheses are unnecessary once unitary evolutions are given.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmComparison.lean#L43-L96
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmComparison.lean#L43-L96

module
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.thm_comparison {a b : ℝ}
    (m : ℕ) (p : ℕ → ℝ) (hp : Monotone p) (ha : p 0 = a) (hb : p (m + 1) = b)
    (K G U V R : ℝ → 𝕄) (Y : ℕ → ℝ → 𝕄) (S : Set ℝ) (hS : S.Countable)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hYreg : ∀ j ≤ m, ∃ Yd : ℝ → 𝕄, IsRegulated Yd (p j) (p (j + 1)) ∧
      ∀ t ∈ Ioo (p j) (p (j + 1)), t ∉ S → HasDerivAt (Y j) (Yd t) t)
    (hYc : ∀ j ≤ m, ContinuousOn (Y j) (Icc (p j) (p (j + 1))))
    (hYd : ∀ j ≤ m, ∀ t ∈ Ioo (p j) (p (j + 1)), t ∉ S →
      HasDerivAt (Y j) (K t - G t - I • (K t * Y j t - Y j t * G t) - R t) t) :
    star (U b) * V b - 1 = (∫ t in a..b, I • (star (U t) * R t * V t)) +
      I • (star (U b) * Y m b * V b) - I • Y 0 a -
      I • ∑ j ∈ Finset.range m,
        star (U (p (j + 1))) * (Y (j + 1) (p (j + 1)) - Y j (p (j + 1))) *
          V (p (j + 1)) := by sorry
