-- Prove2me | Theorems.hex_f5.hex_58.Thm_UpperTheory_stdSeries_orbit_coordinate_change_of_odd_inert
-- name    : UpperTheory.stdSeries_orbit_coordinate_change_of_odd_inert
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:28:50.131544+00:00
-- url     : https://prove2.me/theorems/f558d3d5-2dd0-5058-9d03-171e3b1506f7
-- title:
--   Upper Theory: std Series orbit coordinate change of odd inert
-- statement:
--   The Upper Theory construction uses the std Series orbit coordinate change of odd inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/StdSeriesOrbitCoordinateChangeOfOddInert.lean#L217-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/StdSeriesOrbitCoordinateChangeOfOddInert.lean#L217-L282

import Mathlib
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_00.hex_dc.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsFrobeniusEquivariantLocalBasisCoordinates
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f0.hex_a4.Def_Development_AutomorphicArithmetic_OrbitLabellings_StdSeriesOrbitCoordinateChangeOfOddInert
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd UpperTheory.G2 Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (OwOK TrDual)
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open UpperTheory.EvenLinearSubstitution

theorem UpperTheory.stdSeries_orbit_coordinate_change_of_odd_inert :
    ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p), UnrOK (MaximalUnramifiedExtension p) p σ → 5 ≤ p → IsResidueClassZero D p →
    ∀ [NeZero (nP D p)], Odd (nP D p) → ∀ om : Fin (nP D p) → MaximalUnramifiedExtension p,
    OwOK (2 * nP D p) σ om (fun r => σ^[nP D p] (om r)) → TrDual (2 * nP D p) σ om (fun r => σ^[nP D p] (om r)) →
    ∀ R : Finset ((Bool × HH D)), (∀ z, ∃! r, r ∈ R ∧ ∃ e : ℕ, posPl D p r e = z) →
    ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E),
    admitted D N N' L L' → StdBases D lam L P → StdBases D lam L' P' →
    ∀ (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), LocBasis D p (YYl D L L') b → TaylorLogMetric.Orthonormal D b →
    ∃ γ : Fin r → (({z // z ∈ R} × Fin (nP D p)) × Fin N × Fin N') → MaximalUnramifiedExtension p,
      (∀ k e, ‖γ k e‖ ≤ 1 ∧ σ (σ (γ k e)) = γ k e) ∧ (∀ e e', ∑ k, σ (γ k e) * γ k e' = if e = e' then 1 else 0) ∧
      ∀ (c : ℂ_[p]) (G : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]),
        (MvPowerSeries.subst (fun v : (Bool × HH D) × Fin N × Fin N' => (MvPowerSeries.C c * MvPowerSeries.X v : MvPowerSeries ((Bool × HH D) × Fin N × Fin N') ℂ_[p]))
          (stdSer D lam (fun _ => 1) P P' G) : MvPowerSeries ((Bool × HH D) × Fin N × Fin N') ℂ_[p]) =
        MvPowerSeries.subst (fun k => (∑ e, MvPowerSeries.C (γ k e : ℂ_[p]) *
          linS (MaximalUnramifiedExtension p).subtype σ (nP D p) (posPl D p) (σ^[nP D p] (om e.1.2)) e.1.1.1 e.2 : MvPowerSeries ((Bool × HH D) × Fin N × Fin N') ℂ_[p]))
          (MvPowerSeries.subst (fun k : D.what₂.Tau × Fin N' × Fin N =>
            (∑ i, MvPowerSeries.C (c * lamC lam (embT D k.1 (b i k.2.1 k.2.2))) * MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p])) G :
            MvPowerSeries (Fin r) ℂ_[p]) := by sorry
