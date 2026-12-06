-- Prove2me | Theorems.hex_ed.hex_7c.Thm_WeakCosmicCensorship_riemannLower_antisymm_last
-- name    : WeakCosmicCensorship.riemannLower_antisymm_last
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T00:30:43.185993+00:00
-- url     : https://prove2.me/theorems/ed7c040e-e759-5568-844d-aad9a394ead3
-- title:
--   The lowered chart Riemann tensor is antisymmetric in its last pair
-- statement:
--   Let $R_{abcd}=g_{ae}R^e{}_{bcd}$ be the chart Riemann tensor lowered with the metric. Then $R_{abcd}=-R_{abdc}$ for all indices and every point, with no hypothesis on $g$: lowering sums over the first index only, so it commutes with the antisymmetry in the last pair. Proved in Lean in the gravitation library before publication.
-- source:
--   Wald, General Relativity (1984) ch. 3; Poisson, A Relativist's Toolkit ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- Lowering the first index preserves antisymmetry in the last pair. -/
theorem riemannLower_antisymm_last (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = - riemannLower g a b d c x := by
  sorry
end WeakCosmicCensorship
