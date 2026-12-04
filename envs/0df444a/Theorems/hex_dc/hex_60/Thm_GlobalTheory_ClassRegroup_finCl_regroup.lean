-- Prove2me | Theorems.hex_dc.hex_60.Thm_GlobalTheory_ClassRegroup_finCl_regroup
-- name    : GlobalTheory.ClassRegroup.finCl_regroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:13:21.506653+00:00
-- url     : https://prove2.me/theorems/dc6069a0-8e6a-59f8-a1a3-ea13fe936701
-- title:
--   Class Regroup: fin Cl regroup
-- statement:
--   The Class Regroup construction uses the fin Cl regroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqVolMulSum.lean#L140-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqVolMulSum.lean#L140-L173

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup
open GlobalTheory.FunObj
variable {D : D7}

theorem GlobalTheory.ClassRegroup.finCl_regroup (V : HSp D) (hV : ∀ φ : D.host.E →+* ℂ, (V.gram.map φ).PosDef)
    {K K'' : Subgroup (GL (Fin V.rank) (Lev.EAf D))} (hK : IsCO V K) (hK'' : IsCO V K'') (hle : K'' ≤ K)
    {μ : Measure (GA D V)} {𝓕 : Set (GA D V)} (hμ : Links.IsMeasDef V K μ 𝓕) (f : GfC V → ℂ)
    (hl : ∀ γ ∈ ratFin V, ∀ x, f (γ * x) = f x) (hr : ∀ k ∈ K.comap (finG V), ∀ x, f (x * k) = f x) :
    μ (K''.comap (Lev.finE V)) ≠ 0 ∧
      ∑ᶠ c : FinCl V K'', ((μ (K''.comap (Lev.finE V))).toReal : ℂ) * ((gamOrd V K'' (Quotient.out c) : ℂ))⁻¹ * f (Quotient.out c) =
        ∑ᶠ c : FinCl V K, ((gamOrd V K (Quotient.out c) : ℂ))⁻¹ * f (Quotient.out c) := by sorry
