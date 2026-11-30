-- Prove2me | Theorems.hex_f1.hex_be.Thm_GlobalTheory_TateLevel_level_pairing_of
-- name    : GlobalTheory.TateLevel.level_pairing_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:54:16.287767+00:00
-- url     : https://prove2.me/theorems/f1becb60-81cd-5f0e-a53f-4dee04fb96a1
-- title:
--   Tate Level: level pairing of
-- statement:
--   The Tate Level construction uses the level pairing of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeLevelPrimePow.lean#L348-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeLevelPrimePow.lean#L348-L404

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDualPairingCyclotomic
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger
import Definitions.hex_32.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2PeriodDatum
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Definitions.hex_b7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeLevelPrimePow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.TateLevel
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL]

theorem GlobalTheory.TateLevel.level_pairing_of (hG : GoodO (Qp := Qp) LL O)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL)))
    (hL1 : L1.T = LinearMap.range (Algebra.linearMap O LL))
    (A A' : GRep G Qp LL O) (LA : Lattice (O := O) A.ρ) (LA' : Lattice (O := O) A'.ρ)
    (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL) (hd : IsDualLat1 PD LA LA' m)
    (e0 : Nonempty (ReciprocityTheory.Def.H2 (repD L1) (⊤ : Submodule O (LL ⧸ L1.T)) ≃ₗ[O] (LL ⧸ L1.T)))
    (hnd : ∀ (ϖ : O), Irreducible ϖ → ∀ (n : ℕ)
      (hI : StableSub LA (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA.T))
      (hI' : StableSub LA' (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA'.T)),
      ∀ c ∈ quotientCocycles LA _ hI, (∀ c' ∈ quotientCocycles LA' _ hI', CobO PD L1 (fun x => (algebraMap O LL ϖ)⁻¹ ^ n *
        m (Formalism.MainNotions.LocalSituation.liftQ LA _ (c x.1)) (A'.ρ x.1 (Formalism.MainNotions.LocalSituation.liftQ LA' _ (c' x.2))))) →
        c ∈ BQ LA _ hI)
    (l : ℕ) (hlL : ((l : ℕ) : LL) ≠ 0) (r : ℕ)
    (hI : StableSub LA (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T))
    (hI' : StableSub LA' (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA'.T)) :
    ∃ β : QuotientCohomology LA' _ hI' →ₗ[O] QuotientCohomology LA _ hI →ₗ[O] (LL ⧸ LinearMap.range (Algebra.linearMap O LL)),
      (∀ c, (∀ y, β y c = 0) → c = 0) ∧
      ∀ (d : ↥(latticeCocycles LA)) (h : redT LA _ d ∈ quotientCocycles LA _ hI) (c' : ↥(quotientCocycles LA' _ hI')),
        β (Submodule.Quotient.mk c') (Submodule.Quotient.mk ⟨redT LA _ d, h⟩) = 0 →
        CobO PD L1 (cupLD LA' m (d : G → A.V) (fun g => (Submodule.Quotient.mk
          ((((l : ℕ) : LL) ^ r)⁻¹ • Formalism.MainNotions.LocalSituation.liftQ LA' _ ((c' : G → ↥LA'.T ⧸
            (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA'.T)) g)) : A'.V ⧸ LA'.T))) := by sorry
