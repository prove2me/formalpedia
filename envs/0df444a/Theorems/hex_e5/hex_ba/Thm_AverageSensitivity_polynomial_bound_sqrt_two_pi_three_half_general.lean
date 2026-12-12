-- Prove2me | Theorems.hex_e5.hex_ba.Thm_AverageSensitivity_polynomial_bound_sqrt_two_pi_three_half_general
-- name    : AverageSensitivity.polynomial_bound_sqrt_two_pi_three_half_general
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-12T14:08:44.590937+00:00
-- url     : https://prove2.me/theorems/e5ba9ae8-6df8-57bd-b8b7-1e364c18ea96
-- title:
--   Average sensitivity bound with exact constant 6/sqrt(2pi)
-- statement:
--   For every $n,d\ge1$ and every real polynomial $p$ in $n$ variables of total degree at most $d$ (no multilinearity assumed),
--
--   $$\mathrm{AS}(\mathrm{sign}\,p)\le \frac{6}{\sqrt{2\pi}}\,d\sqrt{n}.$$
--
--   Here $\mathrm{AS}$ is average sensitivity on the uniform sign cube with $\mathrm{sign}(0)=1$. The bound follows from the three-half edge comparison via multilinearization, valid for all $n,d\ge1$ with the exact constant $6/\sqrt{2\pi}$.
-- source:
--   mvp593/math average-sensitivity (Apache-2.0; OAI model OpenAI, coupling Lagdive-Aglave-Damre, integration Anchen0823/Max Petersen).

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_5c.hex_cc.Def_AvgSensBundleCore
open OAI.LeanBlast.GotsmanLinial
set_option autoImplicit false

namespace AverageSensitivity

theorem polynomial_bound_sqrt_two_pi_three_half_general {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (p : MvPolynomial (Fin n) ℝ) (hdegree : p.totalDegree ≤ d) :
    averageSensitivity (polynomialThreshold p) ≤
      ((6:ℝ)/Real.sqrt (2*Real.pi))*(d:ℝ)*Real.sqrt (n:ℝ)  := by sorry

end AverageSensitivity
