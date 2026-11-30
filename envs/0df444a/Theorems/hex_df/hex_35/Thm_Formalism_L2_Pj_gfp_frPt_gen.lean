-- Prove2me | Theorems.hex_df.hex_35.Thm_Formalism_L2_Pj_gfp_frPt_gen
-- name    : Formalism.L2.Pj.gfp_frPt_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:54:22.244714+00:00
-- url     : https://prove2.me/theorems/df358ba7-3717-47a2-8375-d173a216708b
-- title:
--   Pj: gfp fr Pt gen
-- statement:
--   The Pj construction uses the gfp fr Pt gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenFrPf.lean#L94-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenFrPf.lean#L94-L139

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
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
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (JetR tvec tmap eigLat IsUnivChart)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {L L' : Type} [Field L] [Field L'] [Algebra c.F L] [Algebra c.F L'] [Algebra L L']

theorem Formalism.L2.Pj.gfp_frPt_gen (hT : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt)
    (htow : ∀ r : c.F, algebraMap c.F L' r = algebraMap L L' (algebraMap c.F L r))
    (x : Sp L ⟶ Xo.X) (hx0 : x ≫ Xo.s = sOf c L) (M : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Fin (Dw.mult τ) → L')
    (hdiag : ∀ τ i, M τ i i = 1) (hlow : ∀ τ i j, j < i → M τ i j = 0) :
    ∃ (y₀ : FrPt Xo c L) (y : FrPt Xo c L'), y₀.x = x ∧ y.x = spMap (algebraMap L L') ≫ x ∧
      ∀ τ i, IsCombAt y.x (fun j => spMap (dualMap (algebraMap L L')) ≫ y₀.u τ j) (M τ i) (y.u τ i) := by sorry
