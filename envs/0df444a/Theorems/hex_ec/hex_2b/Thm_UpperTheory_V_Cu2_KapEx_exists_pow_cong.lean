-- Prove2me | Theorems.hex_ec.hex_2b.Thm_UpperTheory_V_Cu2_KapEx_exists_pow_cong
-- name    : UpperTheory.V.Cu2.KapEx.exists_pow_cong
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T17:17:59.951047+00:00
-- url     : https://prove2.me/theorems/ec2bd4e4-e3f2-5e8f-9872-58018bc6faf8
-- title:
--   Kap Ex: exists pow cong
-- statement:
--   The Kap Ex construction uses the exists pow cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PKapEx.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PKapEx.lean#L47-L54

import Definitions.hex_8c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_TwistIne
import Definitions.hex_60.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_NotLtOfCoprime
import Definitions.hex_cd.hex_2b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormEqOne
import Definitions.hex_e3.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_PKapEx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_57.hex_39.Thm_GlobalTheory_TameQuot_exists_pow_cong
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu2
open UpperTheory.V.Cu2.KapEx

theorem UpperTheory.V.Cu2.KapEx.exists_pow_cong {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    {l : ℕ} [Fact l.Prime] (f : Γ →* (Qbar l)ˣ) (hf : Continuous f) : ∃ d : ℕ, 0 < d ∧ ∀ g, f g ^ d ∈ W l := by sorry
