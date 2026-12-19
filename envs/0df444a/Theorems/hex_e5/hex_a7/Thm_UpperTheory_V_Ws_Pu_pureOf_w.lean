-- Prove2me | Theorems.hex_e5.hex_a7.Thm_UpperTheory_V_Ws_Pu_pureOf_w
-- name    : UpperTheory.V.Ws.Pu.pureOf_w
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T12:58:10.166743+00:00
-- url     : https://prove2.me/theorems/e5a749f8-656a-59b1-8f1a-8f15956bc870
-- title:
--   Pu: pure Of w
-- statement:
--   The Pu construction uses the pure Of w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/PosOfMulPosOfPos.lean#L123-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/PosOfMulPosOfPos.lean#L123-L153

import Definitions.hex_4e.hex_14.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_ArithmeticPointDecomposition
import Definitions.hex_93.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CharacteristicPolynomialRoots_LeKerPt
import Definitions.hex_af.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsNormVEqPrimePowLeFinrank
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_4a.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_BlockDet
import Definitions.hex_22.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_SmallCont
import Definitions.hex_71.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_WtChar
import Definitions.hex_ad.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_FrobIn
import Definitions.hex_b7.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_PureDet
import Definitions.hex_2c.hex_a9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerTail
import Definitions.hex_70.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_PosOfMulPosOfPos
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.GalN.V
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC Formalism.MainNotions.N ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.Pu.pureOf_w :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] (ι : PadicAlgCl l ≃+* ℂ) (L : IntermediateField ℚ Ω) [NumberField L]
      (r : G ℚ Ω →* M4 (PadicAlgCl l)) (ρ : G L Ω →* GL (Fin 4) (PadicAlgCl l)) (κ : G L Ω →* (PadicAlgCl l)ˣ) (Z : Set (HeightOneSpectrum (𝓞 L))), Z.Finite →
      (∀ g, (W.mat ρ g).charpoly = (r (resQ L g)).charpoly.scaleRoots (κ g : PadicAlgCl l)) →
      (∀ w ∉ Z, ∀ A : ValuationSubring Ω, IsPlaceOver A w → ∀ p : ℕ, p.Prime → A.valuation (p : Ω) < 1 → ∀ (f : ℕ) (σ : G L Ω), 0 < f → IsFrob A (p ^ f) σ →
        ∀ x ∈ (W.mat ρ σ).charpoly.roots, ∀ y ∈ (W.mat ρ σ).charpoly.roots, y ≠ 0 → ‖ι x‖ < (p : ℝ) ^ f * ‖ι y‖) → PureW ι r := by sorry
