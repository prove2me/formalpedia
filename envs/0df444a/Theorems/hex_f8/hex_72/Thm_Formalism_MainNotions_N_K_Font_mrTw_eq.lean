-- Prove2me | Theorems.hex_f8.hex_72.Thm_Formalism_MainNotions_N_K_Font_mrTw_eq
-- name    : Formalism.MainNotions.N.K.Font.mrTw_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:47:30.177738+00:00
-- url     : https://prove2.me/theorems/f8722018-7858-5b20-8f06-5db0081653bb
-- title:
--   Font: mr Tw eq
-- statement:
--   The Font construction uses the mr Tw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L186-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/IsDROfWpIso.lean#L186-L190

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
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
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions
variable {D : D7} (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)

theorem Formalism.MainNotions.N.K.Font.mrTw_eq {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i)) (x : D.nd.X i) :
    twistM (TruncatedSeriesCountingIdentities.locC (TruncatedSeriesCountingIdentities.CoefExt.self i w hw) (rO D.nd i r x)) (TruncatedSeriesCountingIdentities.chi1C (TruncatedSeriesCountingIdentities.CoefExt.self i w hw))⁻¹ =
      TBa.MsW i r hw x := by sorry
