-- Prove2me | Theorems.hex_df.hex_1b.Thm_GlobalTheory_HeightDefinite_Generic_exists_frame
-- name    : GlobalTheory.HeightDefinite.Generic.exists_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:26:34.160586+00:00
-- url     : https://prove2.me/theorems/df1bab4a-b739-5923-8960-291988681d48
-- title:
--   Generic: exists frame
-- statement:
--   The Generic construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsReadingDensKNrmTieU.lean#L52-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsReadingDensKNrmTieU.lean#L52-L74

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupPTGePf
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PointwiseNormSectionEqFlagDomainNorm
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormConjugatePointsEqPointwise
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspRestrictCompInt
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_25.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PnContinuous
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsReadingDensKNrmTieU
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_b1.hex_83.Thm_GlobalTheory_PeriodOnto_exists_frame
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.HeightDefinite GlobalTheory.HeightDefinite.Generic

theorem GlobalTheory.HeightDefinite.Generic.exists_frame {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
    (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) (xR : ℝ)
    (fn : ∀ σ : c.F →+* ℂ, FrPt Xo c (CAt σ) → Ix Dw → ℝ) (hx : 0 < xR)
    (hfn : GlobalTheory.FrameNorm.FnPin (fun σ => Formalism.L2.PjFree.Unf.ofPj (U σ)) xR fn)
    (σ : c.F →+* ℂ) (y : FrPt Xo c (CAt σ)) :
    ∃ (k : (U (goodOf c σ)).Comp) (x : ((U (goodOf c σ)).X k).dom), ∀ a n, Dom a n → ∀ f ∈ sec Xo c a n,
      Formalism.L2.Pj.ptNorm (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) σ (fn σ) (ex Dw a n) f y =
        recNrm (U (goodOf c σ)) xR a n f k x.1 := by sorry
