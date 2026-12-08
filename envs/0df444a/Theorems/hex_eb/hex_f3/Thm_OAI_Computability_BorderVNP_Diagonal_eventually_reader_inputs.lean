-- Prove2me | Theorems.hex_eb.hex_f3.Thm_OAI_Computability_BorderVNP_Diagonal_eventually_reader_inputs
-- name    : OAI.Computability.BorderVNP.Diagonal.eventually_reader_inputs
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T16:03:13.971478+00:00
-- url     : https://prove2.me/theorems/ebf37a82-f325-5866-b6c4-8ffc377b6a78
-- title:
--   One polynomial bound supplies reader inputs across a fixed characteristic
-- statement:
--   Fix a paid identity and auxiliary scalars in characteristic $q$, and $0<\sigma<\rho$. Suppose the physical resource count is eventually polynomially bounded in the advice scale $M_n$. There is a polynomially bounded function $T$ such that every fixed polynomial in $T(M_n)$ eventually grows more slowly than the batch size $\lfloor 2^{n^\rho}\rfloor$. For all sufficiently large $n$, $T(M_n)$ covers the physical count. Any border approximation to the signed degree-$n$ table with at most $\lfloor 2^{n^\sigma}\rfloor$ gates supplies a common field and an advised chart whose reader inputs fit that bound. This works for all fields of characteristic $q$, variable orderings, and permitted team counts and multiplicity widths.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalUniformResources.lean#L50

import Mathlib
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
-- OAI.Computability.BorderVNP.DiagonalUniformResources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]


theorem eventually_reader_inputs (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (physical : ℕ → ℕ) {W e : ℕ}
    (hphysical : ∀ᶠ n : ℕ in atTop, physical n ≤ W*(adviceScale σ ρ n+1)^e) :
    ∃ ceiling : ℕ → ℕ, PolynomiallyBounded ceiling ∧
      (∀ A C : ℕ, ∀ᶠ n : ℕ in atTop, A*(ceiling (adviceScale σ ρ n)+1)^C < stretch ρ n) ∧
      ∀ᶠ n : ℕ in atTop, let T := ceiling (adviceScale σ ρ n)
        physical n ≤ T ∧ ∀ k, k+1 = n → ∀ s ≤ stretch σ n, ∀ teams ≤ physical n,
        ∀ multBits ≤ physical n,
        ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
          BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
          ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
            ReaderInputs chart teams (stretch ρ n) multBits T := by sorry

end Diagonal

end BorderVNP
end Computability
end OAI

end
