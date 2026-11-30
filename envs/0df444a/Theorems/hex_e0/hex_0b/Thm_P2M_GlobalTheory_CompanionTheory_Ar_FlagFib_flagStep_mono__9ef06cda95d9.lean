-- Prove2me | Theorems.hex_e0.hex_0b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_FlagFib_flagStep_mono__9ef06cda95d9
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_FlagFib_flagStep_mono__9ef06cda95d9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:52.067849+00:00
-- url     : https://prove2.me/theorems/e00b5388-d6c0-5ed2-8f8d-2ccae25de1a8
-- title:
--   P2 M Global Theory Companion Theory Ar Flag Fib flag Step mono  9ef06cda95d9: P2 M Global Theory Companion Theory Ar Flag Fib flag Step mono  9ef06cda95d9
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flag Fib flag Step mono  9ef06cda95d9 construction uses the P2 M Global Theory Companion Theory Ar Flag Fib flag Step mono  9ef06cda95d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OrthogonalMetricFlagDegree.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OrthogonalMetricFlagDegree.lean#L18-L20

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_ae.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitNatCastStalk
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_37.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFlagBasisAtStalkStatement
import Definitions.hex_5b.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFrameSpansGenericStatement
import Definitions.hex_85.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelBaseChangeStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelProjectiveGenericFibreStatement
import Definitions.hex_75.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricHermitianBundleStatement
import Definitions.hex_b2.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricFlagDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagFib
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar

theorem P2M_GlobalTheory_CompanionTheory_Ar_FlagFib_flagStep_mono__9ef06cda95d9 {Ω E' : Type} [Field Ω] [AddCommGroup E'] [Module Ω E'] {r : ℕ} (b : Fin r → E') {i i' : ℕ} (h : i ≤ i') :
    flagStep Ω b i ≤ flagStep Ω b i' := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«FlagFib».«flagStep_mono'» := P2M_GlobalTheory_CompanionTheory_Ar_FlagFib_flagStep_mono__9ef06cda95d9
