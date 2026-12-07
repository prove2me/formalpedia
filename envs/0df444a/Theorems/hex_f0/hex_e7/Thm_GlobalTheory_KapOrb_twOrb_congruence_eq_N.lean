-- Prove2me | Theorems.hex_f0.hex_e7.Thm_GlobalTheory_KapOrb_twOrb_congruence_eq_N
-- name    : GlobalTheory.KapOrb.twOrb_congruence_eq_N
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:22:32.923942+00:00
-- url     : https://prove2.me/theorems/f0e7dc71-68cc-5f62-81ea-7e93bbaf0c88
-- title:
--   Kap Orb: tw Orb congruence eq N
-- statement:
--   The Kap Orb construction uses the tw Orb congruence eq N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralCongruenceLevelEqCount.lean#L22-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralCongruenceLevelEqCount.lean#L22-L103

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_b8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralEqWeightedLatticeOrbitCountStatement
import Definitions.hex_ab.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCentralizerStabilizerEqLatticeStabilizerStatement
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackOfTranslatedStandardLatticeMulIntegralGLStatement
import Definitions.hex_5c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeEqIffSameIntegralGLCosetStatement
import Definitions.hex_74.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntegralHermitianCompletionStatement
import Definitions.hex_4c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCommutingEqMulNormOneTorusStatement
import Definitions.hex_7f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeMulEqMulLeftImageStatement
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCommutingOfMemNormOneTorusStatement
import Definitions.hex_9f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeSelfDualOfUnitaryStatement
import Definitions.hex_e4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeStableIffPrincipalCongruenceStatement
import Definitions.hex_4c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemPrincipalCongruenceSubgroupIffStatement
import Definitions.hex_10.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartCentralizerIffTorusIntegralUnitsStatement
import Definitions.hex_28.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralCongruenceLevelEqCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
open GlobalTheory GlobalTheory.KapOrb

theorem GlobalTheory.KapOrb.twOrb_congruence_eq_N : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E), Bridge w K e → ∀ (k : ℕ) (t : K.O), K.Small t → GlobalTheory.UnitLemma.val K.O (algebraMap K.O K.E t) = k → ∀ (n : ℕ) (Q : (w.adicCompletion E)[X]) (B : GlobalTheory.UnitLemma.InvAlg K) (u x : B.A), Q.Separable → Fits w e B Q u → u = 1 + algebraMap K.O B.A t * B.g → ∀ (γ : GLw n w) (hγ : γ ∈ UL n w), IsModel w e B u x γ → twOrb (MonoidHom.id (UL n w)) (KL n w) ⟨γ, hγ⟩ (({g : UL n w | g.1 ∈ congSet w n k} : Set (UL n w)).indicator 1) = ((B.N x : ℚ) : ℂ) := by sorry
