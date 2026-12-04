-- Prove2me | Theorems.hex_ff.hex_9b.Thm_GlobalTheory_LKCx_Regroup_phi_spec
-- name    : GlobalTheory.LKCx.Regroup.phi_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:23:23.295433+00:00
-- url     : https://prove2.me/theorems/ff9bfce2-7f84-5482-a630-663b27c5ac47
-- title:
--   Regroup: phi spec
-- statement:
--   The Regroup construction uses the phi spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullSumRegroup.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullSumRegroup.lean#L45-L56

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_43.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MkEqIffRelAndOutRel
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsSamePolarization
import Definitions.hex_9b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkIffOfRel
import Definitions.hex_b2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermEqOfSimilitudeRelStatement
import Definitions.hex_cc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkNormSqEqSimilitudeFactorStatement
import Definitions.hex_34.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularElementSeparableMinpoly
import Definitions.hex_7e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumRegroupFibreBijStatement
import Definitions.hex_e7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedDenominatorsNonzeroTerms
import Definitions.hex_71.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePolynomialsBoundedDenom
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicConjugateOfTrivialisation
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteBadPlacesPairs
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalTermIntegralExpression
import Definitions.hex_f1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotMkEqIffPositiveScalarFormIsomorphicStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjByCarryingUnitMemPositiveSimilitudeFormGroupStatement
import Definitions.hex_9b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelOfConjInGroupOfCommonFormStatement
import Definitions.hex_dd.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjOfRelSimilitudePairsSameFormStatement
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullSumRegroup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.Regroup
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKCx.Regroup.phi_spec {G : HTGroup p} (q : FCls G) (Q : Cls G) (y : G.Cˣ) (s : ℚ) (hs : 0 < s)
    (hβ : ((Quot.out Q).β : G.C) = algebraMap ℚ G.C s * (y * (Quot.out q).β * sh G y))
    (hm : ((y⁻¹ * (Quot.out Q).γ * y, (Quot.out Q).c) : G.Cˣ × ℚˣ) ∈ grp G (Quot.out q).β) :
    ∃ y₁ : G.Cˣ, ∃ s₁ : ℚ, 0 < s₁ ∧
      ((Quot.out Q).β : G.C) = algebraMap ℚ G.C s₁ * (y₁ * (Quot.out q).β * sh G y₁) ∧
      ∃ hm₁ : ((y₁⁻¹ * (Quot.out Q).γ * y₁, (Quot.out Q).c) : G.Cˣ × ℚˣ) ∈ grp G (Quot.out q).β,
        phi q Q = ConjClasses.mk ⟨_, hm₁⟩ := by sorry
