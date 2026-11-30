-- Prove2me | Theorems.hex_e5.hex_af.Thm_GlobalTheory_CompanionTheory_SaGen_DensePair_fin_proj_fin_ne
-- name    : GlobalTheory.CompanionTheory.SaGen.DensePair.fin_proj_fin_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:13:17.733953+00:00
-- url     : https://prove2.me/theorems/e5afcb93-e3c3-5b2b-b01d-167e8059b881
-- title:
--   Dense Pair: fin proj fin ne
-- statement:
--   The Dense Pair construction uses the fin proj fin ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseDiagonalTwoPlaces.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseDiagonalTwoPlaces.lean#L76-L78

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_f8.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlaces
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.DensePair
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SaGen.DensePair.fin_proj_fin_ne {v u : HeightOneSpectrum (𝓞 F)} (h : v ≠ u) (y : u.adicCompletion F) :
    (placeMapFin v).proj ((placeMapFin u).inj y) = 0 := by sorry
