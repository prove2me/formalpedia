-- Prove2me | Theorems.hex_f9.hex_9f.Thm_GlobalTheory_CompanionTheory_ChartAlg_flat_of_etale
-- name    : GlobalTheory.CompanionTheory.ChartAlg.flat_of_etale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:54.848424+00:00
-- url     : https://prove2.me/theorems/f99fa8a2-3ba7-549c-ab02-1c2103bc70c1
-- title:
--   Chart Alg: flat of etale
-- statement:
--   The Chart Alg construction uses the flat of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L227-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L227-L236

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O R G : Type} [CommRing O] [CommRing R] [CommRing G] [Algebra O R] [Algebra O G]

theorem GlobalTheory.CompanionTheory.ChartAlg.flat_of_etale {d : ℕ} (t : Fin d → G)
    (h : (MvPolynomial.eval₂Hom (algebraMap O G) t : MvPolynomial (Fin d) O →+* G).Etale) :
    Module.Flat O G := by sorry
