-- Prove2me | Theorems.hex_e0.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_FlagFib_FibOrth_core_span
-- name    : GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth.core_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:22:48.754689+00:00
-- url     : https://prove2.me/theorems/e092f253-49eb-5b28-8ece-479e1034f244
-- title:
--   Fib Orth: core span
-- statement:
--   The Fib Orth construction uses the core span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OrthogonalMetricHermitianBundle.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OrthogonalMetricHermitianBundle.lean#L30-L53

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_ae.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitNatCastStalk
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_70.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstStalk
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_93.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtEigen
import Definitions.hex_39.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricHermitianBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagFib GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth
open GroundTheory.Heights₂.Heights LieTangent
variable {L : Type} [Field L]
variable [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.FlagFib.FibOrth.core_span {R V F : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup F] [Module ℂ F]
    (C : InnerProductSpace.Core ℂ F) (f : V →+ F) (φ : R → ℂ) (hs : ∀ r x, f (r • x) = φ r • f x) (A A' : Set V)
    (h : ∀ x ∈ A, ∀ x' ∈ A', C.inner (f x) (f x') = 0) :
    ∀ x ∈ Submodule.span R A, ∀ x' ∈ Submodule.span R A', C.inner (f x) (f x') = 0 := by sorry
