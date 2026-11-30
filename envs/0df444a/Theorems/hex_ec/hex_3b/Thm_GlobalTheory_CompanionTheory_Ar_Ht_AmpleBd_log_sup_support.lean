-- Prove2me | Theorems.hex_ec.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_log_sup_support
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd.log_sup_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:59:04.900937+00:00
-- url     : https://prove2.me/theorems/ec3b98ad-58e9-51b9-ba09-97c9a8bc7e76
-- title:
--   Ample Bd: log sup support
-- statement:
--   The Ample Bd construction uses the log sup support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AmpleHeightBounds.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AmpleHeightBounds.lean#L17-L45

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBoundStatement
import Definitions.hex_13.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNormStatement
import Definitions.hex_53.hex_25.Def_ReciprocityTheory_SemistableReduction_LogNormCoeffSubLeBlockSphereLogMean
import Definitions.hex_e9.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd.log_sup_support {ι : Type} [Fintype ι] (x : ι → L) (hx : ∃ i, x i ≠ 0) :
    (Function.support fun v : FinitePlace L => Real.log (⨆ i, v (x i))).Finite := by sorry
