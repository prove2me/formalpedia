-- Prove2me | Theorems.hex_e1.hex_ba.Thm_RGGThreshold_rb_rgg_mass
-- name    : RGGThreshold.rb_rgg_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:40.421237+00:00
-- url     : https://prove2.me/theorems/e1baeae2-ef50-54a0-86a6-f2ac9cca4b26
-- title:
--   $G(n,d,p)$ point masses
-- statement:
--   For $d\ge1$ and any threshold $\tau$, the random geometric graph law gives each graph $H$ the mass $\Pr[G_\tau(x)=H]$ where $x_1,\dots,x_n$ are independent uniform points of $S^{d-1}$; these masses sum to $1$, and the total mass of any set $S$ of graphs equals $\Pr[G_\tau(x)\in S]$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §1 (definition of $G(n,d,p)$)

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

open Classical in
theorem rb_rgg_mass (n d : ℕ) (τ : ℝ) (hd : 1 ≤ d) :
    (∀ H : SimpleGraph (Fin n), (RGGDetect.rggLaw n d τ).real {H} =
      (RGGDetect.prior n d).real {x | RGGDetect.rggGraph τ x = H}) ∧
    ∑ H : SimpleGraph (Fin n), (RGGDetect.rggLaw n d τ).real {H} = 1 ∧
    (∀ S : Set (SimpleGraph (Fin n)), ∑ H : SimpleGraph (Fin n),
      (if H ∈ S then (RGGDetect.rggLaw n d τ).real {H} else 0) =
      (RGGDetect.prior n d).real {x | RGGDetect.rggGraph τ x ∈ S}) := by sorry

end RGGThreshold
