-- Prove2me | Theorems.hex_e9.hex_91.Thm_ModularHypQEC_eq_S64
-- name    : ModularHypQEC.eq_S64
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:40.900735+00:00
-- url     : https://prove2.me/theorems/e991c025-3be2-531d-9d71-465bbc4385ca
-- title:
--   Eq. (S64) (Section S10 B) — $d_{\mathrm{res}}\le d\le d_{\mathrm{string}}$
-- statement:
--   For the colour code on a connected three-coloured triangulation $T^\triangle$ of a closed orientable surface of genus $\ge1$: $d_{\mathrm{res}}\le d\le d_{\mathrm{string}}$. Here $d$ is the X distance (S59), and $d_{\mathrm{string}}$ is the minimum, over the homologically non-trivial cycles $\alpha$ of the colour code tiling $T$ and the colours $C$, of $2|\alpha_C|=|X^\alpha_C|$ (S55).
--
--   Differences from the source:
--   - generalization: semi-hyperbolic colour codes $8.8.8$-$|F^\triangle|$-$L$ (Section S10 B heading) → every colour code on a connected three-coloured triangulation of a closed orientable surface of genus $\ge1$; reason: reading R7: the argument uses only the colour-code structure; every semi-hyperbolic colour code is such a triangulation
--   - encoding: the trivalent three-face-colourable tiling $T$ and the Z logical matrix $L$ → the dual triangulation $T^\triangle$; "$Lx\neq0$" as "$x$ is not a sum of X stabilizers"; reason: the same codes; for $Hx=0$ the two conditions agree for every Z logical matrix
--   - reading: $w_{\mathrm{string}}(\alpha)$ "$:= \ldots_{C}\,2|\alpha_C|$" (S55) over "homologically non-trivial cycles $\alpha$" → the minimum over colours $C$ and over all non-trivial 1-cycles of $T$ (sets of edges with even degree at every vertex); reason: (S55) is "the weight of the shortest stringlike error", a minimum; cycles form a group under symmetric difference (Section S9), and a minimal non-trivial 1-cycle has a non-trivial simple component with no more edges of any colour
-- source:
--   Higgott, Sayginel, Heras, He, Jochym-O'Connor, Senior, Zhang, Edlich, Spencer, McEwen, Gidney, Bausch, Kohli, Neven, Low-Overhead Quantum Error Correction with Boundary-Connected Planar Modules, arXiv:2610.03682v1, Eq. (S64) (Section S10 B), SI p. 79 (PDF 98)

import Mathlib
import Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ModularHypQEC

/-- **Eq. (S64)** (Section S10 B), arXiv:2610.03682v1, SI p. 79 (PDF 98).

For the colour code on a connected three-coloured triangulation of a closed orientable surface
of genus `≥ 1`: `d_res ≤ d ≤ d_string`, with `d` the X distance (S59) and `d_string` the minimum
over homologically non-trivial cycles `α` of `T` and colours `C` of `2|α_C|` (S55). -/
theorem eq_S64 (T : ColourTriangulation) (hT : T.IsColourCodeSurface) : T.dres ≤ T.xDistance ∧ T.xDistance ≤ T.dstring := by sorry

end ModularHypQEC
