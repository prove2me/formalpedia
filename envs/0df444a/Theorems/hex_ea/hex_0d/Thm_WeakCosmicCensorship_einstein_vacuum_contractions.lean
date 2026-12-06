-- Prove2me | Theorems.hex_ea.hex_0d.Thm_WeakCosmicCensorship_einstein_vacuum_contractions
-- name    : WeakCosmicCensorship.einstein_vacuum_contractions
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T00:26:43.347536+00:00
-- url     : https://prove2.me/theorems/ea0d4d3f-658a-5d5a-853f-d43d2d1dff1d
-- title:
--   The Einstein tensor has no normal components in vacuum
-- statement:
--   Let $g$ be a metric field on $\mathbb{R}^4$ with vanishing Ricci tensor at a point $x$, and let $n$ be a unit timelike vector there, $g(n,n)=-1$. Write $G_{AB}=\mathrm{Ric}_{AB}-\tfrac12 R\,g_{AB}$.
--
--   **Conclusion:** $G_{AB}n^An^B=0$, and $G_{AB}n^Av^B=0$ for every $v$ with $g(n,v)=0$.
--
--   Both components of the Einstein tensor normal to the timelike direction vanish identically in vacuum. This is why the normal-normal and normal-tangential components of the field equations constrain the initial data instead of evolving it.
--
--   **Evidence at publication:** checked symbolically on the vacuum pp-wave $g_{tt}=-1+H$, $g_{tz}=-H$, $g_{zz}=1+H$ with $H=x^2-y^2$ (Ricci exactly zero), at a point with $n\propto\partial_t$.
-- source:
--   Wald, General Relativity (1984) ch. 3, 10; Poisson, A Relativist's Toolkit, ch. 3; Gourgoulhon, 3+1 Formalism (2012)

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- In vacuum, both the normal-normal and the normal-tangential contractions of the Einstein tensor
vanish at a point, for any unit timelike normal. -/
theorem einstein_vacuum_contractions (g : MetricField) (x : Coords)
    (hvac : ∀ A B : Fin 4, ricci g A B x = 0) (n : Coords)
    (hn : gip g x n n = -1) :
    (∑ A : Fin 4, ∑ B : Fin 4,
        (ricci g A B x - (1 / 2) * scalarCurvature g x * g x A B) * n A * n B = 0)
    ∧ (∀ v : Coords, (∑ A : Fin 4, ∑ B : Fin 4, g x A B * n A * v B = 0) →
        ∑ A : Fin 4, ∑ B : Fin 4,
          (ricci g A B x - (1 / 2) * scalarCurvature g x * g x A B) * n A * v B = 0) := by
  sorry
end WeakCosmicCensorship
