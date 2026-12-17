-- Prove2me | Theorems.hex_ea.hex_85.Thm_GlobalTheory_FlagAmple_BorelWeil_coeff_cm
-- name    : GlobalTheory.FlagAmple.BorelWeil.coeff_cm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:41:09.967941+00:00
-- url     : https://prove2.me/theorems/ea858220-3446-5c01-a7b7-a532d4481332
-- title:
--   Borel Weil: coeff cm
-- statement:
--   The Borel Weil construction uses the coeff cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagSteps.lean#L202-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagSteps.lean#L202-L222

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.BorelWeil
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
variable {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j) (μ : Fin N → ℤ)
open Classical

theorem GlobalTheory.FlagAmple.BorelWeil.coeff_cm (τ : D.host.E →+* ℂ) (hτ : τ (A.H.rt : D.host.E) = A.H.rt0) (a : Fin (S.Dw.mult τ))
    (ha : (a : ℕ) < N) :
    ∑ y : DV.Rt D.what₂.Tau N, μ y.2 * rootEx S.Dw (DV.tauEmb D y.1) y.2 ⟨τ, a⟩ =
      ∑ t, if DV.tauEmb D t = τ then μ ⟨a, ha⟩ else 0 := by sorry
