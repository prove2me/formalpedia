-- Prove2me | Theorems.hex_f2.hex_b4.Thm_GlobalTheory_CompanionTheory_LocDual_Q_dual_core
-- name    : GlobalTheory.CompanionTheory.LocDual.Q.dual_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:49.979243+00:00
-- url     : https://prove2.me/theorems/f2b4c55f-c3ba-5ead-b2cd-360958ded32a
-- title:
--   Q: dual core
-- statement:
--   The Q construction uses the dual core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/DualQOfTopInj.lean#L408-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/DualQOfTopInj.lean#L408-L564

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_a3.hex_89.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotient
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Definitions.hex_e4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCocycle
import Definitions.hex_69.hex_72.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCoboundaryStatement
import Definitions.hex_24.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicCupTwoCochainLocallyConstant
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Q
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.LocDual.Q.dual_core (PD : PeriodData G Qp K₀ K B BdR) (hTop : TopInj PD)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [IsDomain O]
    [Algebra O LL] [IsFractionRing O LL] (hG : GoodO (Qp := Qp) LL O)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = LinearMap.range (Algebra.linearMap O LL))
    (A A' : GRep G Qp LL O) (LA : Lattice (O := O) A.ρ) (LA' : Lattice (O := O) A'.ρ)
    (P : A.V →ₗ[LL] A'.V →ₗ[LL] LL) (hdual : IsDualLat1 PD LA LA' P)
    (hdual' : ∀ x, x ∈ LA.T ↔ ∀ y ∈ LA'.T, ∃ a : O, P x y = algebraMap O LL a)
    (ϖ : O) (hϖ : Irreducible ϖ) (r : ℕ)
    (hI : StableSub LA (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T))
    (hI' : StableSub LA' (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA'.T))
    (hFM : Finite (O ⧸ Ideal.span {ϖ ^ r}))
    (hFW : Finite (↥LA.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T)))
    (hFW' : Finite (↥LA'.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA'.T)))
    (N : ℕ) (hlO : (N : O) ∈ Ideal.span {ϖ ^ r}) (χ : G →* (ZMod N)ˣ)
    (ψ₀ : (O ⧸ Ideal.span {ϖ ^ r}) →+ ZMod N) (hψ1 : ∀ x, (∀ o, ψ₀ (o * x) = 0) → x = 0)
    (hψ2 : ∀ ψ : (O ⧸ Ideal.span {ϖ ^ r}) →+ ZMod N, ∃ o, ∀ x, ψ x = ψ₀ (o * x))
    (u : G → O) (hu : ∀ g, algebraMap O LL (u g) = ((cycLL PD LL g : LLˣ) : LL))
    (hk : ∀ g, ∃ k : ℕ, (k : ZMod N) = (χ g : ZMod N) ∧ (k : O) - u g ∈ Ideal.span {ϖ ^ r})
    (halc : ∀ m, IsLocallyConstant fun g => actQ LA _ hI g m)
    (halc' : ∀ m, IsLocallyConstant fun g => actQ LA' _ hI' g m)
    (hC : TopChars G N χ) (hL : PairLeft G N χ) (hR : PairRight G N χ) :
    (∀ S, BQ LA _ hI ≤ S → S ≤ quotientCocycles LA _ hI → ∀ c ∈ quotientCocycles LA _ hI,
      (∀ c' ∈ quotientCocycles LA' _ hI', (∀ s ∈ S, CobO PD L1 (cupQ LA LA' P ϖ r s c')) →
        CobO PD L1 (cupQ LA LA' P ϖ r c c')) → c ∈ S) ∧
    (∀ S', BQ LA' _ hI' ≤ S' → S' ≤ quotientCocycles LA' _ hI' → ∀ c' ∈ quotientCocycles LA' _ hI',
      (∀ c ∈ quotientCocycles LA _ hI, (∀ s ∈ S', CobO PD L1 (cupQ LA LA' P ϖ r c s)) →
        CobO PD L1 (cupQ LA LA' P ϖ r c c')) → c' ∈ S') := by sorry
