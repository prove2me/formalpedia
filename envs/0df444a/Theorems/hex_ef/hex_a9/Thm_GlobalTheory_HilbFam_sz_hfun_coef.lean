-- Prove2me | Theorems.hex_ef.hex_a9.Thm_GlobalTheory_HilbFam_sz_hfun_coef
-- name    : GlobalTheory.HilbFam.sz_hfun_coef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:43:49.537264+00:00
-- url     : https://prove2.me/theorems/efa92c07-8bac-59aa-a279-330457e94e34
-- title:
--   Hilb Fam: sz hfun coef
-- statement:
--   The Hilb Fam construction uses the sz hfun coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinCoefficientValuationBound.lean#L226-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinCoefficientValuationBound.lean#L226-L361

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_94.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastAtEmbeddingRingOps
import Definitions.hex_10.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHilbertEisensteinFourierCoeffFamilyStatement
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaFactorPowTwoMul
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelHilbertEisensteinQuasiPeriodStatement
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitOfHilbertLatticeHasLevelStatement
import Definitions.hex_09.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastInverseDifferentElement
import Definitions.hex_1a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastRatCastAndExpRat
import Definitions.hex_35.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaConstTermEqRationalValueStatement
import Definitions.hex_ce.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinCoefficientValuationBound
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open NumberField UpperHalfPlane FractionalIdeal
open scoped nonZeroDivisors
open scoped Classical MatrixGroups

theorem GlobalTheory.HilbFam.sz_hfun_coef : _root_.GlobalTheory.LatJet.EisExp →
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], 2 ≤ Module.finrank ℚ F →
    ∀ (s N : ℕ) (L : _root_.GlobalTheory.HilbFam.Lat F), 1 ≤ s → 0 < N → _root_.GlobalTheory.HilbFam.HasLevel N L →
    ∀ [IsGalois ℚ F] (z : ClassGroup (𝓞 F) → ℚ), _root_.GlobalTheory.HilbFam.ZetaVals (2 * s) z →
    ∀ (l : ℕ) [Fact l.Prime] (lam : algebraicClosure ℚ ℂ →+* ℂ_[l]) (κ : _root_.GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.Emb F → ℕ)
      (Ch : ℍ → ℂ) (M b : ℕ) (e ρ₀ ρ : ℝ), 0 ≤ e →
    (∀ C, -(padicValRat l (z C / 2 ^ Module.finrank ℚ F) : ℝ) ≤ e) → ¬ l ∣ M →
    ![0, ((M * l ^ b : ℕ) : F)] ∈ L →
    (∀ v ∈ L, ∀ i : _root_.GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.Emb F,
      _root_.GlobalTheory.LatVal.Sz l lam ρ₀ ((i (v 0) : ℝ) : ℂ)) →
    b + (padicValInt l (discr F) : ℝ) / Module.finrank ℚ F + ρ₀ ≤ ρ →
    _root_.GlobalTheory.QFam.QAll (_root_.GlobalTheory.LatVal.Sz l lam ρ) N Ch →
    _root_.GlobalTheory.QFam.QAll (_root_.GlobalTheory.LatVal.Sz l lam
      (e + s * (padicValInt l (discr F) : ℝ) + 2 * s * b * Module.finrank ℚ F +
        (∑ i, κ i : ℕ) * ρ)) N (_root_.GlobalTheory.HilbFam.hfun (2 * s) L κ Ch) := by sorry
