-- Prove2me | Theorems.hex_dc.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Lines_lattice_line
-- name    : GlobalTheory.CompanionTheory.Ar.Lines.lattice_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:59:44.768554+00:00
-- url     : https://prove2.me/theorems/dc135307-5317-56af-ba7f-75d0c7f36dfb
-- title:
--   Lines: lattice line
-- statement:
--   The Lines construction uses the lattice line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/ShortVectorOfSubmodule.lean#L93-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/ShortVectorOfSubmodule.lean#L93-L247

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_ef.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PLineDegreeBundle
import Definitions.hex_1a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_BaseChangeIndex
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_7b.hex_31.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtensionStatement
import Definitions.hex_88.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndexStatement
import Definitions.hex_1f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMatrixPosDefConjugateStatement
import Definitions.hex_0d.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LinearIndependentCoordinatesDenominatorStatement
import Definitions.hex_82.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HermitianLatticeDegreeEqBundleDegreeStatement
import Definitions.hex_71.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinatesStatement
import Definitions.hex_e0.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ShortVectorOfSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines
noncomputable section
open scoped ComplexOrder nonZeroDivisors
open Matrix

theorem GlobalTheory.CompanionTheory.Ar.Lines.lattice_line (K : Type) [Field K] [NumberField K] (n : ℕ) (F : HermLattice K n)
    (K' : Type) [Field K'] [NumberField K'] [Algebra K K'] (v : Fin n → K') (hv : v ≠ 0) :
    ∃ (K'' : Type) (_ : Field K'') (_ : NumberField K'') (_ : Algebra K K'') (x : Fin n → K''), x ≠ 0 ∧
      x ∈ Submodule.span (𝓞 K'') ((fun (w : Fin n → K) j => algebraMap K K'' (w j)) '' F.lattice) ∧
      F.lineDegree K' v ≤ -mean K'' (fun τ => Real.log (Real.sqrt
        (star (fun j => τ (x j)) ⬝ᵥ (F.metric (τ.comp (algebraMap K K'')) *ᵥ fun j => τ (x j))).re)) := by sorry
