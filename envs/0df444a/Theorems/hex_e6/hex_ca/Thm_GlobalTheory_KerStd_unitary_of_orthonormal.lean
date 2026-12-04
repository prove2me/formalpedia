-- Prove2me | Theorems.hex_e6.hex_ca.Thm_GlobalTheory_KerStd_unitary_of_orthonormal
-- name    : GlobalTheory.KerStd.unitary_of_orthonormal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:46:02.674294+00:00
-- url     : https://prove2.me/theorems/e6ca0f44-bbfc-5344-8122-abc538c46e82
-- title:
--   Ker Std: unitary of orthonormal
-- statement:
--   The Ker Std construction uses the unitary of orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryMatrixOfOrthonormalLocalBasisAllPlaces.lean#L408-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryMatrixOfOrthonormalLocalBasisAllPlaces.lean#L408-L451

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKurFrobTauEmbPosPl
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMatrixOfOrthonormalLocalBasisAllPlaces
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_d3.hex_22.Thm_GlobalTheory_PadicPlaceBound_norm_int_le_one
import Theorems.hex_42.hex_2a.Thm_GlobalTheory_PadicPlaceBound_norm_prime_padicComplex
import Theorems.hex_8f.hex_91.Thm_GlobalTheory_PadicPlaceBound_smallIdeal_isPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open Formalism.L2.KerInert.RepFrame (lamB lamBc LamONB)
open GlobalTheory.PadicPlaceBound (smallIdeal norm_int_le_one smallIdeal_isPrime norm_prime_padicComplex)
open scoped Pointwise
open GlobalTheory.KerStd.UnitaryMat

theorem GlobalTheory.KerStd.unitary_of_orthonormal : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p), UnrOK (MaximalUnramifiedExtension p) p σ → 5 ≤ p → IsResidueClassZero D p → hP D p = 0 → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E), admitted D N N' L L' → StdBases D lam L P → StdBases D lam L' P' → ∀ (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), LocBasis D p (YYl D L L') b → TaylorLogMetric.Orthonormal D b → ∃ γ : Fin r → (OrbitPlaces.Pl D × Fin N × Fin N') → MaximalUnramifiedExtension p, (∀ i j, ‖γ i j‖ ≤ 1 ∧ σ (σ (γ i j)) = γ i j) ∧ (∀ j j', ∑ i, σ (γ i j) * γ i j' = if j = j' then 1 else 0) ∧ ∀ (c : ℂ_[p]) (G : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]), (MvPowerSeries.subst (fun v : OrbitPlaces.Pl D × Fin N × Fin N' => (MvPowerSeries.C c * MvPowerSeries.X v : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p])) (stdSer D lam (fun _ => 1) P P' G) : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p]) = MvPowerSeries.subst (fun i => (∑ j, MvPowerSeries.C (γ i j : ℂ_[p]) * MvPowerSeries.X j : MvPowerSeries (OrbitPlaces.Pl D × Fin N × Fin N') ℂ_[p])) (thOrth D lam c b G) := by sorry
