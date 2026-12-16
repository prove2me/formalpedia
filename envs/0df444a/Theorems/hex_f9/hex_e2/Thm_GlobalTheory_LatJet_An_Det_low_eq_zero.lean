-- Prove2me | Theorems.hex_f9.hex_e2.Thm_GlobalTheory_LatJet_An_Det_low_eq_zero
-- name    : GlobalTheory.LatJet.An.Det.low_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:14:29.060989+00:00
-- url     : https://prove2.me/theorems/f9e20231-58ac-51b4-8bc1-59e78caabb26
-- title:
--   Det: low eq zero
-- statement:
--   The Det construction uses the low eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetDeterminantOfDeRham.lean#L182-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetDeterminantOfDeRham.lean#L182-L222

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieImageCorrespondence
import Definitions.hex_f6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetGroupMorphismBaseChange
import Definitions.hex_f4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneOfSurjective
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_9d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetDeterminantOfDeRham
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.PeriodFamily
open GlobalTheory.LatJet GlobalTheory.LatJet.An
open scoped Classical Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.Det
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {𝔠 : FracId (FR E)} {φ : I → E →+* ℂ}

theorem GlobalTheory.LatJet.An.Det.low_eq_zero [IsCMField E] (hφ : IsCMType φ) {c : Ideal (OF E)} (hc : c ≠ ⊥) {y : (Af E)ˣ} (T : CxPt 𝔠 φ (lattice c y))
    {ε : ℤˣ} {P : T.U.u.Λ →+ HdR T.X.A} (hP : IsPeriodMap ε T.U.u P) {d : T.U.u.Λ →₀ ℂ} {j : Fin (Module.finrank ℚ (FR E))}
    (h1 : hol _ d = Pi.single j 1) (h2 : ahol _ d = 0) (i : I) : T.low i (Finsupp.linearCombination ℂ P d) = 0 := by sorry
