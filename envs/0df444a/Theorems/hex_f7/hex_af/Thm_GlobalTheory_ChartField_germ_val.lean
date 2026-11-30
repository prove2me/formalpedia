-- Prove2me | Theorems.hex_f7.hex_af.Thm_GlobalTheory_ChartField_germ_val
-- name    : GlobalTheory.ChartField.germ_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:44:05.825674+00:00
-- url     : https://prove2.me/theorems/f7afd63f-2814-56f8-82c5-de6a66427308
-- title:
--   Chart Field: germ val
-- statement:
--   The Chart Field construction uses the germ val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/SvalValueAt.lean#L55-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/SvalValueAt.lean#L55-L81

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_3f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioFirstPartialLaw
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SvalValueAt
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh GlobalTheory.FrameBiextId
open GlobalTheory GlobalTheory.ChartField
variable {S : Type} [CommRing S] {d : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
  {x0 : Sp S ⟶ X0} {x x' : ∀ m, jOG x0 d m 1 ⟶ t.G}

theorem GlobalTheory.ChartField.germ_val {G : FGLaw S d} (A : Germ.OAct (𝓞 E) G) {e : ∀ m, FrTyG t x0 d x m} {wP : PrimTyG t} {k : ℕ}
    {F : LB.Sec (LPow t.G t.PP.L k (Over.mk x0))} {f : PS S 1 d} (h : IsGermG t x0 d x A.act e wP k F f)
    {m n : ℕ} {y : (jOG x0 d m n).left} {J} (hJ : Good t.PP.L y J) (u : Q S d n) :
    sval (φ := fun _ : Fin 1 => (snd (Over.mk x0) t.G).left) (ε := fun _ => (k : ℤ)) F
        (lift (jBaseG x0 d m n) (PP m x u)).left y J =
      VV m y (sb ![u] f) * ((val wP (PP m x u).left y J * ee x e y J u (ac (AQ A H.w0) u)) ^ k).val := by sorry
