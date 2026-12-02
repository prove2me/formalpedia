-- Prove2me | Theorems.hex_e2.hex_07.Thm_OAI_Erdos970_Erdos970Dependency_SiegelWalfisz_siegel_walfisz
-- name    : OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.siegel_walfisz
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T01:30:27.202532+00:00
-- url     : https://prove2.me/theorems/e207b4d7-a105-5214-a3e8-e2477e02a548
-- title:
--   Siegel–Walfisz theorem: primes in progressions to moduli up to a power of log X, with error X/(log X)^M
-- statement:
--   The Siegel–Walfisz theorem in the form OpenAI's Lean proof of the Fourier upper bound applies (module ConvolutionDyadicProgressions, which counts primes in short intervals of progressions to choose transform lengths).
--
--   **The statement.** For all real $A, M > 0$ there are $C > 0$ and $X_0 \ge 3$ such that for every real $X \ge X_0$, every modulus $q \ge 1$ with $q \le (\log X)^A$ and every integer $r$ coprime to $q$,
--   $$\Bigl|\,\#\{p \text{ prime} : 0 < p \le X,\ p \equiv r \pmod q\} - \frac{\mathrm{li}(X)}{\varphi(q)}\Bigr| \;\le\; \frac{C\,X}{(\log X)^M},$$
--   where $\mathrm{li}(X) = \int_2^X dt/\log t$ (`logarithmicIntegral`, zero-based at $2$) and $\varphi$ is Euler's totient. The count is `intervalPrimes 0 X q r`: the primes $p$ with $0 < p \le X$ and $p \equiv r \pmod q$ (as integers).
--
--   **Formalization note.** The statement is OpenAI's, verbatim (with natural logarithms; the constants $C$, $X_0$ may depend on $A$ and $M$, ineffectively as in the classical theorem). OpenAI defines `logarithmicIntegral` in a module that imports PrimeNumberTheoremAnd; the definition is restated here unchanged.
--
--   **Status and route.** Published Open as a leaf of a reduction of `OAI.LinearAlgebra.FiniteFourier.fourierComplexity_upper`. OpenAI proves it through its Siegel development (a zero-free region, Siegel's bound for exceptional zeros and contour estimates) on top of PrimeNumberTheoremAnd and StrongPNT; that closure is not ported here. Siegel–Walfisz is Proved on prove2.me in other encodings, for example SWPort.Davenport.siegel_walfisz_ap and ArtinPrimitiveRoots.siegel_walfisz, so a translation to this encoding may be the shortest proof.
-- source:
--   A. Walfisz, Zur additiven Zahlentheorie. II, Mathematische Zeitschrift 40 (1936), 592–607, https://doi.org/10.1007/BF01218882; statement as in OpenAI's Lean development, used for the upper bound of OpenAI, The logarithmic exponent of finite Fourier transforms, OpenAI Math Release preprint, November 24, 2026 (result families 130 and 379); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/Jacobsthal/Estimates/SiegelWalfisz.lean (declaration OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.siegel_walfisz); Apache License 2.0

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_71.hex_53.Def_OAIQ556U000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Erdos970

section

namespace Erdos970Dependency.SiegelWalfisz
open _root_.Filter _root_.MeasureTheory
open scoped Topology
open ErdosPrimeInputs.PrimeCountAbel (logarithmicIntegral)

theorem siegel_walfisz (A M : ℝ) (hA : 0 < A) (hM : 0 < M) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (q : ℕ) (r : ℤ), 0 < q → IsCoprime r (q:ℤ) →
      (q:ℝ) ≤ (Real.log X)^A →
      |((intervalPrimes 0 X q r).card:ℝ)-logarithmicIntegral X/(q.totient:ℝ)| ≤
        C*X/(Real.log X)^M := by
  sorry

end Erdos970Dependency.SiegelWalfisz

end

end Erdos970

end OAI
end
