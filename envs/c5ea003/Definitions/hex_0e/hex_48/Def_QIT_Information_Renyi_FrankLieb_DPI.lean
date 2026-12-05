-- Prove2me | Definitions.hex_0e.hex_48.Def_QIT_Information_Renyi_FrankLieb_DPI
-- name    : QIT_Information_Renyi_FrankLieb_DPI
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:06:39.769676+00:00
-- url     : https://prove2.me/theorems/0e48fcb8-830f-5c19-9a76-cb844c0c245d
-- title:
--   Frank--Lieb DPI assembly
-- statement:
--   Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
--   including the source-facing extended-real theorem. ### Source regularization surface for singular PSD references
--
--   Matrix-level Stinespring lift associated to a trace-preserving Kraus family.  This is the same Stinespring isometry used by `stinespringLiftState`, but it is stated for an arbitrary matrix input.  It lets the low-`α` `Q` route handle a PSD reference operator without first normalizing it into a state. The matrix-level Stinespring lift preserves positive semidefiniteness. Quadratic-form expansion for a Kraus map.  This is the reusable support-domain calculation: testing `Φ(N)` on an output vector is the sum of the input quadratic forms of `N` on the Kraus-pulled vectors.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/FrankLieb/DPI.lean

import Definitions.hex_bb.hex_48.Def_QIT_Information_Entropy_RelativeEntropyTraceLog
import Definitions.hex_76.hex_8b.Def_QIT_Information_Renyi_FrankLieb_Concavity
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Definitions.hex_65.hex_05.Def_QIT_Information_Renyi_RenyiDPI_HighAlpha
import Mathlib.Data.Fintype.Basic
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb DPI assembly

Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
including the source-facing extended-real theorem.
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement





/-- Matrix-level Stinespring lift associated to a trace-preserving Kraus
family.

This is the same Stinespring isometry used by `stinespringLiftState`, but it is
stated for an arbitrary matrix input.  It lets the low-`α` `Q` route handle a
PSD reference operator without first normalizing it into a state. -/
def stinespringLiftMatrix {b : Type v} {κ : Type w}
    [Fintype b] [DecidableEq b] [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (X : CMatrix a) : CMatrix (Prod b κ) :=
  (MatrixMap.krausStinespringIsometry K hTP).matrix * X *
    Matrix.conjTranspose (MatrixMap.krausStinespringIsometry K hTP).matrix

/-- The matrix-level Stinespring lift preserves positive semidefiniteness. -/
theorem stinespringLiftMatrix_posSemidef
    {b : Type v} {κ : Type w} [Fintype b] [DecidableEq b]
    [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    {X : CMatrix a} (hX : X.PosSemidef) :
    (stinespringLiftMatrix K hTP X).PosSemidef := by
  simpa [stinespringLiftMatrix] using
    hX.mul_mul_conjTranspose_same
      (MatrixMap.krausStinespringIsometry K hTP).matrix







/-! ### Source regularization surface for singular PSD references -/

/-- Quadratic-form expansion for a Kraus map.

This is the reusable support-domain calculation: testing `Φ(N)` on an output
vector is the sum of the input quadratic forms of `N` on the Kraus-pulled
vectors. -/
theorem matrixMap_ofKraus_quadraticForm_sum
    {b : Type v} {κ : Type w} [Fintype b] [DecidableEq b] [Fintype κ]
    (K : κ → Matrix b a ℂ) (N : CMatrix a) (y : b → ℂ) :
    dotProduct (star y) (Matrix.mulVec ((MatrixMap.ofKraus K) N) y) =
      ∑ k : κ, dotProduct (star (Matrix.mulVec (Matrix.conjTranspose (K k)) y))
        (Matrix.mulVec N (Matrix.mulVec (Matrix.conjTranspose (K k)) y)) := by
  simp [MatrixMap.ofKraus, Matrix.sum_mulVec, dotProduct_sum, Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Kraus maps preserve finite-dimensional support domination.

If `M` is supported by a PSD reference `N`, then applying the same completely
positive Kraus map to both matrices preserves that support relation.  This is
the matrix-level domain bridge needed for the source `ρ ≪ σ` branch of the
high-`α` sandwiched Renyi theorem. -/
theorem matrixMap_ofKraus_supports
    {b : Type v} {κ : Type w} [Fintype b] [DecidableEq b] [Fintype κ]
    (K : κ → Matrix b a ℂ)
    {M N : CMatrix a} (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    Matrix.Supports ((MatrixMap.ofKraus K) M) ((MatrixMap.ofKraus K) N) := by
  intro y hy
  have hqsum_zero :
      (∑ k : κ, dotProduct (star (Matrix.mulVec (Matrix.conjTranspose (K k)) y))
        (Matrix.mulVec N (Matrix.mulVec (Matrix.conjTranspose (K k)) y))) = 0 := by
    have hqform :
        dotProduct (star y) (Matrix.mulVec ((MatrixMap.ofKraus K) N) y) = 0 := by
      rw [hy]
      simp
    simpa [matrixMap_ofKraus_quadraticForm_sum K N y] using hqform
  have hq_nonneg :
      ∀ k ∈ (Finset.univ : Finset κ),
        0 ≤ dotProduct (star (Matrix.mulVec (Matrix.conjTranspose (K k)) y))
          (Matrix.mulVec N (Matrix.mulVec (Matrix.conjTranspose (K k)) y)) := by
    intro k _hk
    exact hN.dotProduct_mulVec_nonneg _
  have hq_zero :
      ∀ k : κ, dotProduct (star (Matrix.mulVec (Matrix.conjTranspose (K k)) y))
          (Matrix.mulVec N (Matrix.mulVec (Matrix.conjTranspose (K k)) y)) = 0 := by
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonneg hq_nonneg).mp hqsum_zero
      k (Finset.mem_univ k)
  have hpull :
      ∀ k : κ, Matrix.mulVec M (Matrix.mulVec (Matrix.conjTranspose (K k)) y) = 0 := by
    intro k
    exact hSupport (Matrix.mulVec (Matrix.conjTranspose (K k)) y)
      ((hN.dotProduct_mulVec_zero_iff
        (Matrix.mulVec (Matrix.conjTranspose (K k)) y)).mp (hq_zero k))
  have hterm :
      ∀ k : κ, Matrix.mulVec (K k * M * Matrix.conjTranspose (K k)) y = 0 := by
    intro k
    calc
      Matrix.mulVec (K k * M * Matrix.conjTranspose (K k)) y =
          Matrix.mulVec (K k) (Matrix.mulVec M
            (Matrix.mulVec (Matrix.conjTranspose (K k)) y)) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by simp [hpull k]
  calc
    Matrix.mulVec ((MatrixMap.ofKraus K) M) y =
        ∑ k : κ, Matrix.mulVec (K k * M * Matrix.conjTranspose (K k)) y := by
          simp [MatrixMap.ofKraus, Matrix.sum_mulVec]
    _ = 0 := by simp [hterm]

/-- Channels preserve finite-dimensional support domination of PSD references.

This is the Schrödinger-picture support-domain counterpart of source
monotonicity: if the input state/operator is supported on the input reference,
then the channel output is supported on the output reference. -/
theorem channel_map_supports
    {b : Type v} [Fintype b] [DecidableEq b]
    (Φ : Channel a b) {M N : CMatrix a} (hN : N.PosSemidef)
    (hSupport : Matrix.Supports M N) :
    Matrix.Supports (Φ.map M) (Φ.map N) := by
  obtain ⟨K, hK⟩ :=
    MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive
  simpa [← hK] using matrixMap_ofKraus_supports K hN hSupport

/-- State/reference support domination is preserved by applying a channel.

This is the source-domain statement `ρ ≪ σ ⇒ Φ(ρ) ≪ Φ(σ)` for PSD matrix
references. -/
theorem channel_applyState_supports_of_supports
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    Matrix.Supports (Φ.applyState ρ).matrix (Φ.map σ) := by
  exact channel_map_supports Φ hσ hSupport

/-- Khatri--Wilde/Gour reference regularization `σ_ε = σ + ε I`.

The singular-reference part of the public sandwiched-Renyi DPI is obtained in
the source by applying the positive-definite theorem to this path and then
taking `ε → 0+`.  This definition keeps that source path explicit and avoids
silently replacing a Schrödinger-picture channel by a unital map. -/
def sandwichedRenyiReferenceRegularization (σ : CMatrix a) (ε : ℝ) : CMatrix a :=
  σ + ε • (1 : CMatrix a)

omit [Fintype a] in
@[simp] theorem sandwichedRenyiReferenceRegularization_zero (σ : CMatrix a) :
    sandwichedRenyiReferenceRegularization σ 0 = σ := by
  simp [sandwichedRenyiReferenceRegularization]



omit [Fintype a] in
/-- The source regularization of a PSD reference is PSD for nonnegative
regularization parameter. -/
theorem sandwichedRenyiReferenceRegularization_posSemidef
    {σ : CMatrix a} (hσ : σ.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    (sandwichedRenyiReferenceRegularization σ ε).PosSemidef := by
  simpa [sandwichedRenyiReferenceRegularization] using
    cMatrix_posSemidef_add_nonneg_smul_one_posSemidef hσ hε































/-- Real-valued finite branch of the sandwiched Renyi divergence against a
PSD reference in the strict low-`α` range.

For `1 / 2 < α < 1`, the source expression uses only the positive-power
functional `Q_α(ρ, σ)`.  The caller must supply positivity of this `Q` value
when using logarithmic order lemmas; this keeps the finite real-valued branch
separate from the extended-real singular case where `Q_α = 0`. -/
def sandwichedRenyiPSDReferenceLowAlpha
    (ρ : State a) (σ : CMatrix a) (hσ : σ.PosSemidef) (α : ℝ) : ℝ :=
  (1 / (α - 1)) * log2 (sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α)





/-- Input-side source regularization curve for the finite PSD-reference
strict low-`α` branch.

The branch is total on `ℝ`; along the source filter `ε → 0+`, it unfolds to
`D̃_α(ρ || σ + εI)` expressed through the PSD-friendly `Q` functional. -/
def sandwichedRenyiPSDReferenceLowAlphaRegularizedInputCurve
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (α : ℝ) (ε : ℝ) : ℝ :=
  if hε : 0 ≤ ε then
    sandwichedRenyiPSDReferenceLowAlpha ρ
      (sandwichedRenyiReferenceRegularization σ ε)
      (sandwichedRenyiReferenceRegularization_posSemidef hσ hε) α
  else
    sandwichedRenyiPSDReferenceLowAlpha ρ σ hσ α

/-- Output-side channel-compatible source regularization curve for the finite
PSD-reference strict low-`α` branch.

The output reference is `Φ(σ + εI)`, not `Φσ + εI`; this is the correct
Schrödinger-picture regularization path. -/
def sandwichedRenyiPSDReferenceLowAlphaRegularizedOutputCurve
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (Φ : Channel a b) (α : ℝ) (ε : ℝ) : ℝ :=
  if hε : 0 ≤ ε then
    sandwichedRenyiPSDReferenceLowAlpha (Φ.applyState ρ)
      (Φ.map (sandwichedRenyiReferenceRegularization σ ε))
      (Φ.mapsPositive (sandwichedRenyiReferenceRegularization σ ε)
        (sandwichedRenyiReferenceRegularization_posSemidef hσ hε)) α
  else
    sandwichedRenyiPSDReferenceLowAlpha (Φ.applyState ρ)
      (Φ.map σ) (Φ.mapsPositive σ hσ) α







































/-- Source-facing formulation of the remaining singular-reference limit gate.

The public theorem allows an arbitrary PSD reference.  The source proves this
from the positive-definite theorem by taking `ε → 0+` along
`σ_ε = σ + εI` and the channel-compatible output path `Φ(σ_ε)`.  This predicate
records the two one-sided convergence obligations needed to turn a family of
regularized positive-definite divergence inequalities into the singular PSD
statement.  The actual regularized divergence curves are parameters so that
their domain witnesses can be supplied by the caller without pretending that
`sandwichedRenyiReference` already has a singular-PSD semantics. -/
def sandwichedRenyiReferenceRegularizationLimitGate
    (regularizedIn regularizedOut : ℝ → ℝ) (DIn DOut : ℝ) : Prop :=
  Filter.Tendsto regularizedIn (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds DIn) ∧
    Filter.Tendsto regularizedOut (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds DOut)















/-- Extended-real strict low-`α` PSD-reference sandwiched Renyi branch.

For `1 / 2 < α < 1`, the source defines singular references through the
positive-power `Q_α` functional.  If `Q_α(ρ, σ) = 0`, the logarithmic branch is
`+∞` because the prefactor `1 / (α - 1)` is negative; otherwise this agrees
with the finite real branch `sandwichedRenyiPSDReferenceLowAlpha`. -/
def sandwichedRenyiPSDReferenceLowAlphaE
    (ρ : State a) (σ : CMatrix a) (hσ : σ.PosSemidef) (α : ℝ) : EReal :=
  if sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α = 0 then
    ⊤
  else
    (sandwichedRenyiPSDReferenceLowAlpha ρ σ hσ α : EReal)

@[simp]
theorem sandwichedRenyiPSDReferenceLowAlphaE_eq_top_of_Q_eq_zero
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (α : ℝ)
    (hQzero : sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α = 0) :
    sandwichedRenyiPSDReferenceLowAlphaE ρ σ hσ α = ⊤ := by
  simp [sandwichedRenyiPSDReferenceLowAlphaE, hQzero]

@[simp]
theorem sandwichedRenyiPSDReferenceLowAlphaE_eq_coe_of_Q_ne_zero
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (α : ℝ)
    (hQne : sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α ≠ 0) :
    sandwichedRenyiPSDReferenceLowAlphaE ρ σ hσ α =
      (sandwichedRenyiPSDReferenceLowAlpha ρ σ hσ α : EReal) := by
  simp [sandwichedRenyiPSDReferenceLowAlphaE, hQne]



/-- Normalize a nonzero PSD reference matrix into a density state.

This is the PSD analogue of `stateOfPosDefReference`, kept local to the
Frank--Lieb PSD-reference endpoint so that the `α = 1/2` argument can use the
already proved normalized-state fidelity monotonicity theorem. -/
def stateOfPSDReference [Nonempty a] (σ : CMatrix a) (hσ : σ.PosSemidef)
    (htr : 0 < σ.trace.re) : State a where
  matrix := (σ.trace.re)⁻¹ • σ
  pos := by
    exact Matrix.PosSemidef.smul hσ (inv_nonneg.mpr (le_of_lt htr))
  trace_eq_one := by
    have htr_im : σ.trace.im = 0 := (Matrix.PosSemidef.trace_nonneg hσ).2.symm
    rw [Matrix.trace_smul]
    apply Complex.ext
    · simp [Complex.real_smul, ne_of_gt htr]
    · simp [Complex.real_smul, htr_im]

@[simp]
theorem stateOfPSDReference_matrix [Nonempty a] (σ : CMatrix a)
    (hσ : σ.PosSemidef) (htr : 0 < σ.trace.re) :
    (stateOfPSDReference σ hσ htr).matrix = (σ.trace.re)⁻¹ • σ :=
  rfl















/-- Finite support-branch formula for the high-`α` PSD-reference sandwiched
Renyi divergence.

For `α > 1`, the source statement uses the usual support convention:
`D̃_α(ρ || σ) = +∞` unless the support of `ρ` is contained in the support of
`σ`.  This real-valued helper is the finite branch, written with the existing
matrix-reference inner operator and PSD trace-power API.  The extended-real
wrapper below supplies the support-domain split. -/
def sandwichedRenyiPSDReferenceHighAlphaFinite
    (ρ : State a) (σ : CMatrix a) (hσ : σ.PosSemidef) (α : ℝ) : ℝ :=
  (1 / (α - 1)) *
    log2 (psdTracePower (sandwichedRenyiReferenceInner ρ σ α)
      (sandwichedRenyiReferenceInner_posSemidef ρ hσ α) α)



























/-- Extended-real high-`α` PSD-reference sandwiched Renyi branch.

This matches the source-domain convention for singular references: if
`ρ` is not supported by `σ`, the value is `+∞`; otherwise the finite branch is
the same power-trace expression used by the positive-definite API. -/
noncomputable def sandwichedRenyiPSDReferenceHighAlphaE
    (ρ : State a) (σ : CMatrix a) (hσ : σ.PosSemidef) (α : ℝ) : EReal :=
  by
    classical
    exact
      if Matrix.Supports ρ.matrix σ then
        (sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α : EReal)
      else
        ⊤

@[simp]
theorem sandwichedRenyiPSDReferenceHighAlphaE_eq_top_of_not_supports
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (α : ℝ)
    (hSupport : ¬ Matrix.Supports ρ.matrix σ) :
    sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α = ⊤ := by
  simp [sandwichedRenyiPSDReferenceHighAlphaE, hSupport]

@[simp]
theorem sandwichedRenyiPSDReferenceHighAlphaE_eq_coe_of_supports
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (α : ℝ)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α =
      (sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α : EReal) := by
  simp [sandwichedRenyiPSDReferenceHighAlphaE, hSupport]





























/-- A state supported by a PSD reference compresses to a state on the
reference's positive spectral support.  This is the state-side object needed
for the Gour support-compression route when the output reference is singular:
the compressed reference is positive definite by
`Matrix.psdSupportCompress_self_posDef`, and the compressed output state keeps
trace one by support. -/
noncomputable def psdSupportCompressedState
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    State (psdSupportIndex σ hσ) :=
  _root_.QIT.psdSupportCompressedState ρ hσ hSupport

@[simp]
theorem psdSupportCompressedState_matrix
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    (psdSupportCompressedState ρ hσ hSupport).matrix =
      psdSupportCompress σ hσ ρ.matrix := rfl

theorem psdSupportCompressedState_reference_posDef
    {σ : CMatrix a} (hσ : σ.PosSemidef) :
    (psdSupportCompress σ hσ σ).PosDef :=
  _root_.QIT.psdSupportCompressedState_reference_posDef hσ



/-- Embedding map from the positive spectral support of a PSD reference back
to the ambient system. -/
noncomputable def psdSupportEmbeddingMap
    (σ : CMatrix a) (hσ : σ.PosSemidef) :
    MatrixMap (psdSupportIndex σ hσ) a :=
  MatrixMap.ofKraus (fun (_ : Unit) => psdSupportIsometry σ hσ)

@[simp]
theorem psdSupportEmbeddingMap_apply
    (σ : CMatrix a) (hσ : σ.PosSemidef)
    (X : CMatrix (psdSupportIndex σ hσ)) :
    psdSupportEmbeddingMap σ hσ X =
      psdSupportIsometry σ hσ * X *
        Matrix.conjTranspose (psdSupportIsometry σ hσ) := by
  simp [psdSupportEmbeddingMap, MatrixMap.ofKraus]

/-- Compression map from the ambient system to the positive spectral support of
a PSD reference. -/
noncomputable def psdSupportCompressionMap
    (σ : CMatrix a) (hσ : σ.PosSemidef) :
    MatrixMap a (psdSupportIndex σ hσ) :=
  MatrixMap.ofKraus
    (fun (_ : Unit) => Matrix.conjTranspose (psdSupportIsometry σ hσ))

@[simp]
theorem psdSupportCompressionMap_apply
    (σ : CMatrix a) (hσ : σ.PosSemidef) (X : CMatrix a) :
    psdSupportCompressionMap σ hσ X =
      psdSupportCompress σ hσ X := by
  simp [psdSupportCompressionMap, psdSupportCompress, MatrixMap.ofKraus]

/-- Restrict a channel to the positive support of an input PSD reference and
the positive support of its output reference.  This is the Gour support-domain
channel used to reduce the singular high-`α` finite branch to the existing
positive-definite theorem. -/
noncomputable def psdSupportRestrictedChannel
    {b : Type v} [Fintype b] [DecidableEq b]
    (Φ : Channel a b) (σ : CMatrix a) (hσ : σ.PosSemidef) :
    Channel (psdSupportIndex σ hσ)
      (psdSupportIndex (Φ.map σ) (Φ.mapsPositive σ hσ)) where
  map :=
    (psdSupportCompressionMap (Φ.map σ) (Φ.mapsPositive σ hσ)).comp
      (Φ.map.comp (psdSupportEmbeddingMap σ hσ))
  completelyPositive := by
    refine MatrixMap.isCompletelyPositive_comp
      (psdSupportCompressionMap (Φ.map σ) (Φ.mapsPositive σ hσ))
      (Φ.map.comp (psdSupportEmbeddingMap σ hσ)) ?_ ?_
    · exact MatrixMap.ofKraus_completelyPositive _
    · exact MatrixMap.isCompletelyPositive_comp Φ.map
        (psdSupportEmbeddingMap σ hσ)
        Φ.completelyPositive (MatrixMap.ofKraus_completelyPositive _)
  tracePreserving := by
    intro X
    let τ : CMatrix b := Φ.map σ
    let hτ : τ.PosSemidef := Φ.mapsPositive σ hσ
    have hEmbedSupport :
        Matrix.Supports ((psdSupportEmbeddingMap σ hσ) X) σ := by
      simpa [psdSupportEmbeddingMap_apply] using
        _root_.QIT.psdSupportIsometry_conj_supports σ hσ X
    have hOutSupport :
        Matrix.Supports (Φ.map ((psdSupportEmbeddingMap σ hσ) X)) τ := by
      simpa [τ] using channel_map_supports Φ hσ hEmbedSupport
    calc
      ((psdSupportCompressionMap τ hτ).comp
          (Φ.map.comp (psdSupportEmbeddingMap σ hσ)) X).trace =
          (psdSupportCompress τ hτ
            (Φ.map ((psdSupportEmbeddingMap σ hσ) X))).trace := by
            simp [τ, psdSupportCompressionMap_apply]
      _ = (Φ.map ((psdSupportEmbeddingMap σ hσ) X)).trace := by
            exact psdSupportCompress_trace_of_supports_right hτ hOutSupport
      _ = ((psdSupportEmbeddingMap σ hσ) X).trace := Φ.tracePreserving _
      _ = X.trace := by
            simp [psdSupportEmbeddingMap_apply, psdSupportIsometry_conj_trace]
  mapsPositive := by
    intro X hX
    exact
      MatrixMap.isCompletelyPositive_mapsPositive
        ((psdSupportCompressionMap (Φ.map σ) (Φ.mapsPositive σ hσ)).comp
          (Φ.map.comp (psdSupportEmbeddingMap σ hσ)))
        (MatrixMap.isCompletelyPositive_comp
          (psdSupportCompressionMap (Φ.map σ) (Φ.mapsPositive σ hσ))
          (Φ.map.comp (psdSupportEmbeddingMap σ hσ))
          (MatrixMap.ofKraus_completelyPositive _)
          (MatrixMap.isCompletelyPositive_comp Φ.map
            (psdSupportEmbeddingMap σ hσ)
            Φ.completelyPositive (MatrixMap.ofKraus_completelyPositive _)))
        X hX

@[simp]
theorem psdSupportRestrictedChannel_map_reference
    {b : Type v} [Fintype b] [DecidableEq b]
    (Φ : Channel a b) (σ : CMatrix a) (hσ : σ.PosSemidef) :
    (psdSupportRestrictedChannel Φ σ hσ).map
        (psdSupportCompress σ hσ σ) =
      psdSupportCompress (Φ.map σ) (Φ.mapsPositive σ hσ) (Φ.map σ) := by
  have hrec :
      psdSupportIsometry σ hσ * psdSupportCompress σ hσ σ *
          Matrix.conjTranspose (psdSupportIsometry σ hσ) = σ := by
    simpa using psdSupportCompress_reconstruct_self σ hσ
  simp [psdSupportRestrictedChannel, psdSupportEmbeddingMap_apply,
    psdSupportCompressionMap_apply, hrec]

@[simp]
theorem psdSupportRestrictedChannel_applyState_compressed
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (Φ : Channel a b) (hSupport : Matrix.Supports ρ.matrix σ) :
    (psdSupportRestrictedChannel Φ σ hσ).applyState
        (psdSupportCompressedState ρ hσ hSupport) =
      psdSupportCompressedState (Φ.applyState ρ) (Φ.mapsPositive σ hσ)
        (channel_applyState_supports_of_supports ρ hσ Φ hSupport) := by
  apply State.ext
  have hrec :
      psdSupportIsometry σ hσ *
          psdSupportCompress σ hσ ρ.matrix *
          Matrix.conjTranspose (psdSupportIsometry σ hσ) =
        ρ.matrix := by
    simpa using
      psdSupportCompress_reconstruct_of_supports
        (M := ρ.matrix) (N := σ) ρ.pos hσ hSupport
  simp [Channel.applyState, psdSupportRestrictedChannel,
    psdSupportEmbeddingMap_apply, psdSupportCompressionMap_apply, hrec]









/-- Source-facing extended-real PSD-reference sandwiched Rényi divergence.

For `α < 1` this uses the positive-power `Q_α` branch.  At `α = 1` it uses
the ordinary trace-log/Umegaki relative entropy with the PSD-reference support
convention.  For `1 < α` it uses the support-aware high-`α` branch. -/
noncomputable def sandwichedRenyiPSDReferenceE
    (ρ : State a) (σ : CMatrix a) (hσ : σ.PosSemidef) (α : ℝ) : EReal :=
  if α < 1 then
    sandwichedRenyiPSDReferenceLowAlphaE ρ σ hσ α
  else if α = 1 then
    relativeEntropyPSDReferenceTraceLogE ρ σ hσ
  else
    sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α

@[simp]
theorem sandwichedRenyiPSDReferenceE_eq_lowAlphaE_of_lt_one
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) {α : ℝ}
    (hα : α < 1) :
    sandwichedRenyiPSDReferenceE ρ σ hσ α =
      sandwichedRenyiPSDReferenceLowAlphaE ρ σ hσ α := by
  simp [sandwichedRenyiPSDReferenceE, hα]

@[simp]
theorem sandwichedRenyiPSDReferenceE_eq_traceLogE_of_eq_one
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) {α : ℝ}
    (hα : α = 1) :
    sandwichedRenyiPSDReferenceE ρ σ hσ α =
      relativeEntropyPSDReferenceTraceLogE ρ σ hσ := by
  subst α
  simp [sandwichedRenyiPSDReferenceE]

@[simp]
theorem sandwichedRenyiPSDReferenceE_eq_highAlphaE_of_one_lt
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) {α : ℝ}
    (hα : 1 < α) :
    sandwichedRenyiPSDReferenceE ρ σ hσ α =
      sandwichedRenyiPSDReferenceHighAlphaE ρ σ hσ α := by
  have hnot_lt : ¬ α < 1 := not_lt.mpr hα.le
  have hne : α ≠ 1 := ne_of_gt hα
  simp [sandwichedRenyiPSDReferenceE, hnot_lt, hne]









end State

end

end QIT


