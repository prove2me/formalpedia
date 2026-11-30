-- Prove2me | Theorems.hex_fc.hex_d9.Thm_OpenProblems_QEDE008_claim
-- name    : OpenProblems.QEDE008.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:56:16.58831+00:00
-- url     : https://prove2.me/theorems/fcd9df50-ec12-50bd-b56d-54ea1b3b965a
-- title:
--   Two vortices on a cube
-- statement:
--   Let $S$ be the boundary of the unit cube with its flat cone metric (eight cone points $v_i$ of angle $3\pi/2$), area $A=6$. Let $G$ solve $-\Delta_zG(z,w)=\delta_w-1/A$ with $\int_SG(\cdot,w)\,dA=0$, and let $R(z)=\lim_{w\to z}\big[G(z,w)+\tfrac1{2\pi}\log d(z,w)\big]$ for $z\notin\{v_i\}$. On $M=\{(z_1,z_2):z_1\ne z_2,\ z_j\notin\{v_i\}\}$ with $\omega=dA(z_1)+dA(z_2)$, let $H=G(z_1,z_2)+\tfrac12(R(z_1)+R(z_2))$. Prove that the Hamiltonian flow has a compact invariant set, inside one energy level, on which its topological entropy is positive.
-- source:
--   QED open problem QED-E008, https://floration.github.io/QED/#QED-E008

import Mathlib
import Definitions.hex_d5.hex_44.Def_QED_E008

namespace OpenProblems.QEDE008
theorem claim : Claim := by sorry
end OpenProblems.QEDE008
