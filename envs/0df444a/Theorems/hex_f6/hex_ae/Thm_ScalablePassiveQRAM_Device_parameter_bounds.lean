-- Prove2me | Theorems.hex_f6.hex_ae.Thm_ScalablePassiveQRAM_Device_parameter_bounds
-- name    : ScalablePassiveQRAM.Device.parameter_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:46.349244+00:00
-- url     : https://prove2.me/theorems/f6ae5a44-adfa-5f18-837a-fefb432a512d
-- title:
--   Footprint size, incident coupling and branch-weight bounds
-- statement:
--   Elementary parameter facts for the passive QRAM device with address length $n\ge 1$.
--
--   Let $F_x$ be the footprint of address $x\in\{0,1\}^n$ (all three qubits of every carrier register visited by the ideal history for $x$, and both qubits of every switch slice on the root-to-$x$ path), let $J_*(\Omega)=\max_j J_j$ be the largest coupling $J_j=\frac\Omega2\sqrt{j(L-j+1)}$, and let $\kappa(\Omega)=\max_q\sum_{\alpha\ni q}J_\alpha$ be the largest coupling weight incident on one auxiliary qubit. Then
--
--   1. $|F_x| = F_n = 10n^2+14n+12$ for every address $x$ (equation (53));
--   2. $\kappa(\Omega)\le 4J_*(\Omega)$ for every $\Omega\ge 0$ (equation (63));
--   3. $J_*(1/L)\le 1/2$ for the explicit witness $\Omega=1/L$;
--   4. for every family of static error terms, the largest error weight meeting one extended branch satisfies $W\le (F_n+3n+3)\,\lambda_{\rm err}$, where $\lambda_{\rm err}$ is the largest error weight incident on a single extended qubit (proof of Corollary 10).
--
--   These are the numerical inputs to the thermal and static noise bounds of Main Result 1.
--
--   **Formalization Note** Item 2 uses the degree bound (every qubit lies in at most four transitions); item 3 is the AM–GM bound $\sqrt{(j+1)(L-j)}\le (L+1)/2$.
-- source:
--   Jain, Dalzell, Hann, Scalable Passive QRAM, STOC 2027 submission #129, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/129.pdf, eq. (53) p.27, eq. (63) p.29, proof of Corollary 10 p.31

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance parameter_boundsDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance parameter_boundsDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem parameter_bounds (n : ℕ) (hn : 1 ≤ n) :
    (∀ x : Address n, (footprint n x).card = footprintSize n) ∧
    (∀ Ω : ℝ, 0 ≤ Ω → kappa n Ω ≤ 4 * jStar n Ω) ∧
    jStar n ((length n : ℝ)⁻¹) ≤ 1/2 ∧
    (∀ E : StaticErrors n, branchWeight E ≤ (footprintSize n + 3*n + 3) * errorIncidence E) := by sorry

end ScalablePassiveQRAM.Device
