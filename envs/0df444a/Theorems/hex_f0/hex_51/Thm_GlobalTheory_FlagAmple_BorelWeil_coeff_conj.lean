-- Prove2me | Theorems.hex_f0.hex_51.Thm_GlobalTheory_FlagAmple_BorelWeil_coeff_conj
-- name    : GlobalTheory.FlagAmple.BorelWeil.coeff_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:42:59.552496+00:00
-- url     : https://prove2.me/theorems/f051563a-e921-5fc0-a132-a7ba260be2b9
-- title:
--   Borel Weil: coeff conj
-- statement:
--   The Borel Weil construction uses the coeff conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagSteps.lean#L226-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagSteps.lean#L226-L251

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

theorem GlobalTheory.FlagAmple.BorelWeil.coeff_conj (τ : D.host.E →+* ℂ) (hτ : τ (A.H.rt : D.host.E) ≠ A.H.rt0) (a : Fin (S.Dw.mult τ))
    (hi : S.Dw.p + S.Dw.q - 1 - a < N) :
    ∑ y : DV.Rt D.what₂.Tau N, μ y.2 * rootEx S.Dw (DV.tauEmb D y.1) y.2 ⟨τ, a⟩ =
      ∑ t, if conjEmb (DV.tauEmb D t) = τ then -μ ⟨S.Dw.p + S.Dw.q - 1 - a, hi⟩ else 0 := by sorry
