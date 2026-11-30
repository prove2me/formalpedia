-- Prove2me | Theorems.hex_25.hex_3b.Thm_FourierAdd_energy_identity
-- name    : FourierAdd.energy_identity
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T15:33:55.39398+00:00
-- url     : https://prove2.me/theorems/253b95cb-f819-43f7-8c71-5f3598c487e0
-- title:
--   Additive energy identity (Plancherel for the representation function):
-- statement:
--   **Additive energy identity** (Plancherel for the representation function):
--   `|G| * â_c r(c)Â² = (|A| |B|)Â² + â_{Ï â  0} |1Ì_A(Ï)|Â² |1Ì_B(Ï)|Â²`.
--
--   ```lean
--   theorem FourierAdd.energy_identity(A B : Finset G) :
--       (Fintype.card G : ℝ) * ∑ c : G, ((rep A B c : ℝ)) ^ 2
--         = ((A.card : ℝ) * (B.card : ℝ)) ^ 2
--           + ∑ ψ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0,
--               ‖dft (indF A) ψ‖ ^ 2 * ‖dft (indF B) ψ‖ ^ 2 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/FourierAdditive.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/FourierAdditive.lean#L231

-- Thm stub generated from Shared/FourierAdditive.lean
import Mathlib
import Definitions.hex_3b.hex_66.Def_Shared_FourierAdditive
import Definitions.hex_17.hex_10.Def_Shared_FourierFiniteAbelian
/-
# A Fourier-analytic sumset theorem on finite abelian groups

Building on `Catalog.Shared.FourierFiniteAbelian`, this file uses the convolution theorem,
Fourier inversion, Parseval's identity and Cauchy–Schwarz to count representations
`c = a + b` with `a ∈ A`, `b ∈ B` in a finite abelian group `G`.

Main results:

* `FourierAdd.conv_indF` : the convolution of two indicators counts representations.
* `FourierAdd.card_mul_rep_eq` : the Fourier counting formula
  `|G| * r_{A,B}(c) = ∑_ψ ψ(c) · 1̂_A(ψ) · 1̂_B(ψ)`.
* `FourierAdd.norm_error_lt` : the nonprincipal characters contribute strictly less than
  `|A| * |B|` when `(|G| - |A|)(|G| - |B|) < |A||B|`.
* `FourierAdd.exists_add_eq` : consequently `A + B = G`.  The hypothesis turns out to be
  *equivalent* to the pigeonhole bound `|A| + |B| > |G|` (see `cardCondition_iff`), so the
  Fourier/Cauchy–Schwarz route reproduces exactly the pigeonhole threshold — Cauchy–Schwarz is
  tight here.
* `FourierAdd.exists_add_eq_of_card_add_card_gt` : the classical pigeonhole corollary.
* `FourierAdd.cardCondition_iff` : the Cauchy–Schwarz hypothesis is *exactly equivalent* to
  `|A| + |B| > |G|`; so the Fourier route recovers, and does not beat, the pigeonhole threshold.
* `FourierAdd.energy_identity` : the exact Plancherel/additive-energy identity
  `|G| * ∑_c r(c)² = (|A||B|)² + ∑_{ψ ≠ 0} |1̂_A(ψ)|² |1̂_B(ψ)|²`.
* `FourierAdd.card_support_rep_ge` : the resulting quantitative covering bound
  `|{c : r(c) > 0}| ≥ |G| (|A||B|)² / ((|A||B|)² + E)`.
-/


open Finset ComplexConjugate FourierFA

open FourierAdd

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem FourierAdd.energy_identity(A B : Finset G) :
    (Fintype.card G : ℝ) * ∑ c : G, ((rep A B c : ℝ)) ^ 2
      = ((A.card : ℝ) * (B.card : ℝ)) ^ 2
        + ∑ ψ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0,
            ‖dft (indF A) ψ‖ ^ 2 * ‖dft (indF B) ψ‖ ^ 2 := by sorry
