-- Prove2me | Theorems.hex_ea.hex_30.Thm_GlobalTheory_ChartPush_sv_of_charts
-- name    : GlobalTheory.ChartPush.sv_of_charts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:55:29.236872+00:00
-- url     : https://prove2.me/theorems/ea308c3b-4e4a-4471-af9c-6c32491edc08
-- title:
--   Chart Push: sv of charts
-- statement:
--   The Chart Push construction uses the sv of charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean#L633-L659
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean#L633-L659

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
open GlobalTheory.FrameAdjSeries
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X} {x0' : Sp S ⟶ X'}
variable {d : ℕ} {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t'.G.left)} {uvec : κ → Fin d → S}
  {x' : ∀ m, jOG x0' d m 1 ⟶ t'.G} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable {e' : ∀ m, FrTyG t' x0' d x' m} {e : ∀ m, FrTyG t x0 d x m}
variable {wP : PrimTyG t} {wP' : PrimTyG t'}

theorem GlobalTheory.ChartPush.sv_of_charts {T : Over X} {T' : Over X'} {pm : (T' ⊗ t'.G).left ⟶ (T ⊗ t.G).left}
    (p₂ : pm ≫ (snd T t.G).left = (snd T' t'.G).left ≫ ν.φ) {a : ℤ} {k : ℕ}
    {s' : LB.Sec (LPow t'.G t'.PP.L a T')} {s : LB.Sec (LPow t.G t.PP.L a T)}
    (h : ∀ (i : t.PP.L.ι) (j : t'.PP.L.ι) (W : (T' ⊗ t'.G).left.Opens)
      (h₀ : W ≤ (snd T' t'.G).left ⁻¹ᵁ ((LB.div (t.PP.L.pull ν.cm.F) t'.PP.L).U ((fun _ => i), j)))
      (h₁ : W ≤ pm ⁻¹ᵁ (LPow t.G t.PP.L a T).U (fun _ => i)) (h₂ : W ≤ (LPow t'.G t'.PP.L a T').U (fun _ => j)),
      (pm.appLE ((LPow t.G t.PP.L a T).U (fun _ => i)) W h₁).hom (s.f (fun _ => i)) =
        ((snd T' t'.G).left.appLE ((LB.div (t.PP.L.pull ν.cm.F) t'.PP.L).U ((fun _ => i), j)) W h₀).hom
          (Units.val (w.s ((fun _ => i), j))) ^ k *
        ((T' ⊗ t'.G).left.presheaf.map (homOfLE h₂).op).hom (s'.f (fun _ => j)))
    (Z : Scheme.{0}) (r : Z ⟶ (T' ⊗ t'.G).left) (z : Z) (J J') (hJ : Good t.PP.L z J) (hJ' : Good t'.PP.L z J') :
    sv t s (r ≫ pm) z J = (om w z J J' (r ≫ (snd T' t'.G).left) ^ k).val * sv t' s' r z J' := by sorry
