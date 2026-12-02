-- Prove2me | Theorems.hex_f2.hex_b0.Thm_HodgeComputer_CycleQ2_normalChart_equation_scales_quadratically
-- name    : HodgeComputer.CycleQ2.normalChart_equation_scales_quadratically
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T13:13:15.688067+00:00
-- url     : https://prove2.me/theorems/f2b0ecb1-9a9b-5883-ac48-d12a13131e32
-- statement:
--   **The NormalChart equation is a quadratic form in the joint variables $(S,W)$; this is why the parent's obstruction is a hypersurface and not a point.**
--
--   Let $F$ be the cyclic sextic
--   $$F=X_0^6+\tfrac12X_0^3X_1X_3X_4+\tfrac12X_0X_2^3X_3X_5+X_1^6+\tfrac12X_1^3X_2X_4X_5+X_2^6+X_3^6+X_4^6+X_5^6,$$
--   let
--   $$\Delta=-9X_0^6X_1^2X_2^3X_3^2X_4^2X_5+\tfrac12X_0X_1^2X_2^6X_3^3X_4^2X_5^2$$
--   be the two-monomial source, and put $\mathrm{gradedLinear}\,S\,W\,Q=\mathrm{chartDivergence}(S,W)-F^2Q$ and
--   $\mathrm{gradedInhomogeneous}\,S=-S^2\Delta$.
--
--   The statement says that the parent's equation
--   $$\mathrm{gradedLinear}\,S\,W\,Q=\mathrm{gradedInhomogeneous}\,S$$
--   is homogeneous of degree **two** in the joint variables $(S,W)$: scaling the denominator $S$ by $a$, every numerator $W_j$ by $a$ and the quotient $Q$ by $a^2$ scales both sides by $a^2$.
--
--   **Why this is the key structural fact for `normalChart_character_zero_degree_three`.** Write the character-zero cubic denominator as $S=\sum_{i=1}^{10}c_i m_i$, with $m_i$ the ten degree-three character-zero monomials. Since $\mathrm{chartDivergence}$ is *linear* in $S$ and *linear* in $W$, the parent's equation reduced modulo $F^2$ is the linear system
--   $$M(c)\,u=b(c),\qquad M(c)=\sum_i c_i M_i,\qquad b(c)=\sum_{i\le j}a_{ij}B_{ij},\quad a_{ii}=c_i^2,\ a_{ij}=2c_ic_j,$$
--   where $M_i$ is the chart matrix of the monomial $m_i$ and $B_{ij}=\mathrm{NF}_{F^2}(m_im_j\Delta)$. The source term is therefore **quadratic in the coefficients $c$**, and so is the obstruction produced by any single dual functional $\lambda$ annihilating the chart columns: $\lambda(S^2\Delta)$ is a homogeneous quadratic form in $c$. Over $\mathbb C$ a nonzero homogeneous quadratic form in two or more variables has nontrivial zeros, so no single $\lambda$ can rule out all denominators at once. Equivalently, over $\mathbb Q$ the consistency condition is the single polynomial condition $\Delta(c)=\det(A(c)^{\mathsf T}A(c))=\sum_I\det(A_I)^2=0$ (Cauchy--Binet) with $A(c)=[M(c)\mid b(c)]$, so the parent's feasible set is a **hypersurface** of density about $1/p$ over $\mathbb F_p$ -- which is exactly why every point certificate for a *generic* denominator says "no numerators exist" while the parent itself stays open.
-- source:
--   Structural companion to HodgeComputer.CycleQ2.normalChart_character_zero_degree_three (Prove2Me 127a2775-eb46-4bc2-ba17-a4373cc73077). Proved in Lean 4 against the platform's own Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474; the proof file is Sol_NormalChartScaling.lean.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

set_option allowUnsafeReducibility true

theorem HodgeComputer.CycleQ2.normalChart_equation_scales_quadratically :
    ∀ (a : ℂ) (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (gradedLinear (a • S) (fun j => a • W j) (a ^ 2 • Q) = a ^ 2 • gradedLinear S W Q) ∧
      (gradedInhomogeneous (a • S) = a ^ 2 • gradedInhomogeneous S) := by
  sorry
