-- Prove2me | Theorems.hex_ff.hex_2d.Thm_P2M_Formalism_MainNotions_G_CountingStatementReduction_mem_bbSpec_one_iff__97a11cafc267
-- name    : P2M_Formalism_MainNotions_G_CountingStatementReduction_mem_bbSpec_one_iff__97a11cafc267
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:16.45467+00:00
-- url     : https://prove2.me/theorems/ff2df888-e775-5dc8-8dd0-0eda98eecb30
-- title:
--   P2 M Formalism Main Notions G Counting Statement Reduction mem bb Spec one iff  97a11cafc267: P2 M Formalism Main Notions G Counting Statement Reduction mem bb Spec one iff  97a11cafc267
-- statement:
--   The P2 M Formalism Main Notions G Counting Statement Reduction mem bb Spec one iff  97a11cafc267 construction uses the P2 M Formalism Main Notions G Counting Statement Reduction mem bb Spec one iff  97a11cafc267 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1476-L1478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1476-L1478

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
attribute [local semireducible] uS

theorem P2M_Formalism_MainNotions_G_CountingStatementReduction_mem_bbSpec_one_iff__97a11cafc267 {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
    (hp : p.Prime) (S0 : UniformizedDVR p O) {σ : Type} (F : MvPolynomial σ (KK O)) :
    F ∈ bbSpec O p σ 1 ↔ InBB (O := O) p F := by sorry

alias «Formalism».«MainNotions».«G».«CountingStatementReduction».«mem_bbSpec_one_iff'» := P2M_Formalism_MainNotions_G_CountingStatementReduction_mem_bbSpec_one_iff__97a11cafc267
