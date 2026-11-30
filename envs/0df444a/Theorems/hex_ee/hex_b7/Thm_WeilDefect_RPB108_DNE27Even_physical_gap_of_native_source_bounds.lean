-- Prove2me | Theorems.hex_ee.hex_b7.Thm_WeilDefect_RPB108_DNE27Even_physical_gap_of_native_source_bounds
-- name    : WeilDefect.RPB108.DNE27Even.physical_gap_of_native_source_bounds
-- status  : Proved
-- author  : @waitingintime
-- created : 2026-10-11T03:16:20.684984+00:00
-- url     : https://prove2.me/theorems/eeb7f764-2212-4da4-8c30-29f3df219803
-- title:
--   DNE27 even: physical gap of native source bounds
-- statement:
--   Use the exact rational data of the even DNE27 input bundle. Coordinates are indexed by $i\in\{0,1,2,3\}$. Write $L_i$ for the lower weights, $n_i$ for native masses, $c_i$ for completed masses, $s_i$ for source-square bounds, $a=11/25$ for the high floor, and $\delta=4/10^{36}$. Let $E$ be a complex normed space, $T:E\to E$ a continuous complex linear map, and $x_i,u_i\in E$. Assume $\|T\|\le1/a$, $\|x_i\|\le n_i$, and $\|u_i\|^2\le s_i$ for every coordinate. For any $z\in\mathbb C^4$, $h\in E$, and real $e$, if $\sum_i L_i|z_i|^2+a\|h\|^2\le e$, then
--
--   $$\delta\left\|\sum_i z_i(x_i-Tu_i)+h\right\|^2\le e.$$
--
--   The result retains all norm, operator and energy attachments as explicit hypotheses. The four coordinates are retained directions, not a zeta-zero quartet. This result does not establish RH, the complete 1.06 positivity theorem or global continuation.
--
--   Approval/restoration note (2026-10-11): The user confirmed approval and merger of Weil PRs #1 and #2. The published source is now included in approved Weil/main at d2b758dfdd01b40887a3cb97524f29013c74c7ba. All 23 RPB108 component modules were checked byte-for-byte against the publication source. The record is restored within its existing conditional/exact-data scope; no original-form attachment or RH claim is added.
-- source:
--   https://github.com/monocap-tech/weil/blob/ada7948cb459fd21d400cd8f2a92e87672e31f2d/WeilDefect/RPB108/DNE27Numerics.lean#L41-L53; exact native declaration WeilDefect.RPB108.DNE27Even.physical_gap_of_native_source_bounds; SHA256 c34fd52113eac1864098b6f45aa0f69b8c323effeec75b12b71e5f49a7f7d6da. Generated rational inputs are custodially pinned; this theorem proves their scalar relations or a conditional norm-space specialization. Original-form realizations and upstream analytic/interval-producer replay are separate tasks.
--
--   Approved source promotion: Weil PR #2 was merged into main at d2b758dfdd01b40887a3cb97524f29013c74c7ba after user approval; source bytes match the original publication pin.

import Definitions.hex_86.hex_e1.Def_RPB108_DNE27Numerics_Even
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open WeilDefect.RPB108 WeilDefect.RPB108.DNE27Even

theorem WeilDefect.RPB108.DNE27Even.physical_gap_of_native_source_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (x source : Fin 4 → E)
    (hT : ‖T‖ ≤ 1/highFloor)
    (hx : ∀ i, ‖x i‖ ≤ nativeMass i)
    (hsource : ∀ i, ‖source i‖^2 ≤ sourceSquare i)
    (z : Fin 4 → ℂ) (h : E) (energy : ℝ)
    (henergy : (∑ i, lower i * ‖z i‖^2) + highFloor*‖h‖^2 ≤ energy) :
    (4/(10^36) : ℝ) * ‖(∑ i, z i • (x i-T (source i))) + h‖^2 ≤ energy := by sorry
