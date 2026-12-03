-- Prove2me | Theorems.hex_e4.hex_f3.Thm_P2M_Formalism_MainNotions_N_K_TBa_ytY___99ced8410a3a
-- name    : P2M_Formalism_MainNotions_N_K_TBa_ytY___99ced8410a3a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:53:33.230468+00:00
-- url     : https://prove2.me/theorems/e4f33842-91c0-5b5d-9daf-17d6077defac
-- title:
--   P2 M Formalism Main Notions N K TBa yt Y   99ced8410a3a: P2 M Formalism Main Notions N K TBa yt Y   99ced8410a3a
-- statement:
--   The P2 M Formalism Main Notions N K TBa yt Y   99ced8410a3a construction uses the P2 M Formalism Main Notions N K TBa yt Y   99ced8410a3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/YtTargetOf.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/YtTargetOf.lean#L93-L95

import Definitions.hex_f5.hex_13.Def_Formalism_AdmissibleDesigns_YtRepZero
import Definitions.hex_ce.hex_71.Def_Formalism_AdmissibleDesigns_YtTargetOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (Formalism.MainNotions.N.RepresentationBoundsCohomology.blk D.R))
variable {i dc r Dd}

theorem P2M_Formalism_MainNotions_N_K_TBa_ytY___99ced8410a3a (hfin : Module.Finite (D.nd.O i) Dd.R') {w : HeightOneSpectrum (𝓞 D.host.E)}
    {hw : w ∈ placesOver D.host.E (D.nd.l i)} (hemb : YtEmbW i dc r Dd hw) (hc : MsContW i r hw) :
    (ytY hfin hemb hc).ρ = ytV i dc Dd hw := by sorry

alias «Formalism».«MainNotions».«N».«K».«TBa».«ytY_ρ» := P2M_Formalism_MainNotions_N_K_TBa_ytY___99ced8410a3a
