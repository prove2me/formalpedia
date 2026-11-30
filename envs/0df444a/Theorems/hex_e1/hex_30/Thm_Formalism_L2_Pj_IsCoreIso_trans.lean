-- Prove2me | Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
-- name    : Formalism.L2.Pj.IsCoreIso.trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:01:49.241537+00:00
-- url     : https://prove2.me/theorems/e1304c89-c0af-52e8-ad4a-0efc82c48c1a
-- title:
--   Is Core Iso: trans
-- statement:
--   The Is Core Iso construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L111-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L111-L131

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Pj.IsCoreIso.trans {T T' T'' : Core D} {h : LawsM T} {h' : LawsM T'} {h'' : LawsM T''} {j : ℕ}
    {fe : T.Q.c.F ≃+* T'.Q.c.F} {Φ : T.R j ≃+* T'.R j}
    {pl : HeightOneSpectrum (𝓞 T.Q.c.F) → HeightOneSpectrum (𝓞 T'.Q.c.F)}
    {fe' : T'.Q.c.F ≃+* T''.Q.c.F} {Φ' : T'.R j ≃+* T''.R j}
    {pl' : HeightOneSpectrum (𝓞 T'.Q.c.F) → HeightOneSpectrum (𝓞 T''.Q.c.F)}
    (A : IsCoreIso h h' j fe Φ pl) (B : IsCoreIso h' h'' j fe' Φ' pl') :
    IsCoreIso h h'' j (fe.trans fe') (Φ.trans Φ') (pl' ∘ pl) := by sorry
