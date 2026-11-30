-- Prove2me | Theorems.hex_f2.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_add
-- name    : GlobalTheory.CompanionTheory.Ar.PB.IsFormQuot.add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:11:54.765268+00:00
-- url     : https://prove2.me/theorems/f2b29bb4-e144-43c3-9022-33972e52bfa8
-- title:
--   Is Form Quot: add
-- statement:
--   The Is Form Quot construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsBlockDiagMapGenBlock.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsBlockDiagMapGenBlock.lean#L75-L82

import Mathlib
import Definitions.hex_d3.hex_db.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenericBlockMatrixIsBlockDiag
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}

theorem GlobalTheory.CompanionTheory.Ar.PB.IsFormQuot.add {s t : Φ} (hs : IsFormQuot y s) (ht : IsFormQuot y t) : IsFormQuot y (s + t) := by sorry
