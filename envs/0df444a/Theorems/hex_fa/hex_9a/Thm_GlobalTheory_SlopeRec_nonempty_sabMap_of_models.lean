-- Prove2me | Theorems.hex_fa.hex_9a.Thm_GlobalTheory_SlopeRec_nonempty_sabMap_of_models
-- name    : GlobalTheory.SlopeRec.nonempty_sabMap_of_models
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:41:39.907046+00:00
-- url     : https://prove2.me/theorems/fa9a118f-0f2e-52cd-821c-567f80df1b6e
-- title:
--   Slope Rec: nonempty sab Map of models
-- statement:
--   The Slope Rec construction uses the nonempty sab Map of models property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasPhiExistsExtAndUnique.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasPhiExistsExtAndUnique.lean#L30-L39

import Mathlib
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonnegOfMemCStarSet
import Definitions.hex_61.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsNonzeroOfGenerator
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordOfIsPullDegId
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PhiCSmulPull
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_3a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasPhiExistsExtAndUnique
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.SlopeRec
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.SlopeRec.nonempty_sabMap_of_models {T : CDVR} {x : Sp T.Fr ⟶ Xo.X} {G G' : SAB H (Sp T.V)} {t t' : SAB H (Sp T.Fr)}
    (m1 : SABMap t Xo.univ.t x) (m2 : SABMap t G (spMap (algebraMap T.V T.Fr)))
    (m1' : SABMap t' Xo.univ.t x) (m2' : SABMap t' G' (spMap (algebraMap T.V T.Fr))) :
    Nonempty (SABMap G' G (𝟙 _)) := by sorry
