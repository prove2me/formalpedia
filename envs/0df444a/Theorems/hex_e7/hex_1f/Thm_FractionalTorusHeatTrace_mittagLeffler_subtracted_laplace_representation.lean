-- Prove2me | Theorems.hex_e7.hex_1f.Thm_FractionalTorusHeatTrace_mittagLeffler_subtracted_laplace_representation
-- name    : FractionalTorusHeatTrace.mittagLeffler_subtracted_laplace_representation
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-03T14:53:58.062379+00:00
-- url     : https://prove2.me/theorems/e71f54de-b65e-5afc-a767-fd97b5902725
-- title:
--   Laplace representation of the $K$-subtracted Mittag-Leffler term ($\beta \in (0, 1)$)
-- statement:
--   Let $\beta \in (0, 1)$, $K \in \mathbb{N}$, and $y > 0$. Then $r \mapsto R_{\beta,K}(r) e^{-yr}$ is Lebesgue integrable on $(0, \infty)$ and satisfies the exact Laplace integral identity
--
--   $$
--   E_{\beta,1}(-y) - \sum_{j=1}^{K} \frac{(-1)^{j-1}}{\Gamma(1 - \beta j)}\,y^{-j} = \int_0^\infty R_{\beta,K}(r)\,e^{-yr}\,dr,
--   $$
--
--   where $E_{\beta,1}(-y) = \sum_{k=0}^\infty \frac{(-y)^k}{\Gamma(\beta k + 1)}$ is the Mittag-Leffler function and $R_{\beta,K}$ is the $K$-term subtracted Mainardi-Wright remainder.
--
--   **Formalization Note** When $K = 0$, the sum over `Finset.Icc 1 0` is empty ($0$) and the identity specializes to $E_{\beta,1}(-y) = \int_0^\infty M_\beta(r) e^{-yr}\,dr$. Under total real Gamma / division-by-zero conventions, terms with $1 - \beta j \in \mathbb{Z}_{\le 0}$ evaluate to $0$.
-- source:
--   Supporting lemma (9B) for FractionalTorusHeatTrace.time_fractional_mittag_leffler_scale_split; Pollard 1948

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem mittagLeffler_subtracted_laplace_representation
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (K : ℕ) (y : ℝ) (hy : 0 < y) :
    IntegrableOn (fun r : ℝ => mainardiWrightRemainder β K r * Real.exp (-y * r))
      (Set.Ioi 0) volume ∧
    FractionalCalc.mittagLeffler β 1 (-y) -
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ (j - 1) / Real.Gamma (1 - β * (j : ℝ))) * y ^ (-(j : ℝ)) =
      ∫ r in Set.Ioi (0 : ℝ), mainardiWrightRemainder β K r * Real.exp (-y * r) ∂volume := by sorry

end FractionalTorusHeatTrace
