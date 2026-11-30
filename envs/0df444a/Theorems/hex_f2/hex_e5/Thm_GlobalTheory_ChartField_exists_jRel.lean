-- Prove2me | Theorems.hex_f2.hex_e5.Thm_GlobalTheory_ChartField_exists_jRel
-- name    : GlobalTheory.ChartField.exists_jRel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:16:46.865819+00:00
-- url     : https://prove2.me/theorems/f2e5b63b-f9d1-57db-8b03-b6788ca39b20
-- title:
--   Chart Field: exists j Rel
-- statement:
--   The Chart Field construction uses the exists j Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/SvalValueAt.lean#L129-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/SvalValueAt.lean#L129-L235

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_3f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioFirstPartialLaw
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SvalValueAt
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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

theorem GlobalTheory.ChartField.exists_jRel [StarRing (𝓞 E)] (hstar : ∀ a : 𝓞 E, star a = H.bar a)
    (hs : Function.Surjective (t.G ⊗ t.G).hom.appTop.hom) (B B' : FB S d (𝓞 E)) {κ : Type} [Fintype κ]
    {tg tg' : κ → (Sp (DualNumber S) ⟶ t.G.left)} {uv uv' : κ → Fin d → S}
    (hc : IsChartG t x0 d B.G.F B.A.act tg uv x) (hc' : IsChartG t x0 d B'.G.F B'.A.act tg' uv' x')
    {e : ∀ m, FrTyG t x0 d x m} {e' : ∀ m, FrTyG t x0 d x' m}
    (hf : IsFrameG t x0 d x B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad e)
    (hf' : IsFrameG t x0 d x' B'.G.F B'.A.act B'.ph1 B'.ph2 B'.sy B'.ad e')
    (Φ Ψ : Q S d 1) (hinv : IsInvPair Φ.1 Ψ.1) (hco : ∀ m n (u : Q S d n), PP m x' u = PP m x (ac Φ u))
    (hl : ∀ i, B'.G.F i = transF B.G.F Φ.1 Ψ.1 i) (hact : ∀ a, B'.A.act a = comp1 Ψ.1 (comp1 (B.A.act a) Φ.1))
    (wP : PrimTyG t) (m : ℕ) :
    ∃ ε : PS S 2 d, JRel m B B' Φ.1 Ψ.1 ε ∧
      ∀ (k : ℕ) (F : LB.Sec (LPow t.G t.PP.L k (Over.mk x0))) (f f' : PS S 1 d),
        IsGermG t x0 d x B.A.act e wP k F f → IsGermG t x0 d x' B'.A.act e' wP k F f' →
        JEq m (ev ![Φ.1] f) (f' * ev (n := 1) ![pt S d 0, comp1 (B'.A.act H.w0) (pt S d 0)] ε ^ k) := by sorry
