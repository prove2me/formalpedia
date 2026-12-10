-- Prove2me | Theorems.hex_e6.hex_5c.Thm_Formalism_MainNotions_ColumnSystems_Pf_softKW
-- name    : Formalism.MainNotions.ColumnSystems.Pf.softKW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T19:06:38.653239+00:00
-- url     : https://prove2.me/theorems/e65cb68d-fda4-5fee-8daf-02c4661156ee
-- title:
--   Pf: soft KW
-- statement:
--   The Pf construction uses the soft KW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NormalWeightCovectorZero.lean#L144-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NormalWeightCovectorZero.lean#L144-L159

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]

theorem Formalism.MainNotions.ColumnSystems.Pf.softKW (S : UniformizedDVR X.p O) (hS : S.SqP) (hD : D1num X) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j))
    (c : Fin X.m) : SoftOK S.w (kWkey O X j i c.succ) 1 (sgKW O X j i c) (dgKW X j i) := by sorry
