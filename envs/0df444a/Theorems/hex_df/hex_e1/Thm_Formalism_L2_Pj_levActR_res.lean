-- Prove2me | Theorems.hex_df.hex_e1.Thm_Formalism_L2_Pj_levActR_res
-- name    : Formalism.L2.Pj.levActR_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:30:31.7885+00:00
-- url     : https://prove2.me/theorems/dfe101db-dfcc-5089-ad39-6712cf2b4e41
-- title:
--   Pj: lev Act R res
-- statement:
--   The Pj construction uses the lev Act R res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SpMapAlgHomId.lean#L143-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SpMapAlgHomId.lean#L143-L149

import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}

theorem Formalism.L2.Pj.levActR_res {c c' : Coeff l} (hle : c.F ≤ c'.F) {G : Type}
    (lev : G → (Dw.La →ₗ[𝓞 E] Dw.La) × (Dw.La →ₗ[𝓞 E] Dw.La)) (g : G) {S : Type} [CommRing S]
    [Algebra c.F S] [Algebra c'.F S] (h : AlgOver c c' hle S) {y y' : FrPt Xo c' S}
    (hy : levActR (Xo := Xo) (c := c') lev g y y') :
    levActR (Xo := Xo) (c := c) lev g (y.res hle h) (y'.res hle h) := by sorry
