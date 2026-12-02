-- Prove2me | Theorems.hex_f1.hex_0c.Thm_Formalism_L2_Herm_TwChJointS_Uloc_g
-- name    : Formalism.L2.Herm.TwChJointS.Uloc_g
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:58:48.160892+00:00
-- url     : https://prove2.me/theorems/f10c689d-93f6-56a2-8106-0a75db984fee
-- title:
--   Tw Ch Joint S: Uloc g
-- statement:
--   The Tw Ch Joint S construction uses the Uloc g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwSymAll.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwSymAll.lean#L12-L17

import Definitions.hex_f8.hex_d0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymP
import Definitions.hex_d0.hex_96.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCHost
import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism Formalism.L2 Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Herm.TwChJointS.Uloc_g {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
    {T : Formalism.L2.Herm.TwChTied D inQ} {H : Formalism.L2.Herm.HermColsCh D} (J : Formalism.L2.Herm.TwChJointS T H) (u : D.what₂.Word)
    (μ : D.what₂.Tup) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ D.R.m) (β : T.Ch u μ i) (v : HeightOneSpectrum (𝓞 D.host.F)) (a : Fin 2)
    (hv : (D.host.g a : 𝓞 D.host.F) ∈ v.asIdeal) (hi : i + 1 ≠ D.R.m) :
    (T.lev u μ i h1 hm β).Uloc v = (H.lev u i h1 hm (J.gOf u μ i β)).Uloc v := by sorry
