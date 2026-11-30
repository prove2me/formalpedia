-- Prove2me | Theorems.hex_ee.hex_bf.Thm_GlobalTheory_RunDepthScale_nusOf_eq_ram_mul_nuStarAt
-- name    : GlobalTheory.RunDepthScale.nusOf_eq_ram_mul_nuStarAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:42:11.385309+00:00
-- url     : https://prove2.me/theorems/eebf84e2-92cd-5248-8d3a-4aff03b78cdb
-- title:
--   Run Depth Scale: nus Of eq ram mul nu Star At
-- statement:
--   The Run Depth Scale construction uses the nus Of eq ram mul nu Star At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NusOfEqRamMulNuStarAt.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NusOfEqRamMulNuStarAt.lean#L69-L74

import Mathlib
import Definitions.hex_b7.hex_ee.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumNatCastMemHeightOneSpectrumIff
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_b1.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NusOfEqRamMulNuStarAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
noncomputable section
open GlobalTheory GlobalTheory.RunDepthScale

theorem GlobalTheory.RunDepthScale.nusOf_eq_ram_mul_nuStarAt : ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (T : Top D) (h : LawsP T) (EX : ErrX D) (j : ℕ), InR D j → letI := T.Q.H.starRing; ∀ la : HeightOneSpectrum (𝓞 T.Q.c.F), nusOf (recB h.toLawsCore) (lR Tp hK j) (fun la' => (nuW (T.Q.Xo j) T.Q.c la' T.Q.l.M (wtA (lR Tp hK j)) Tp.nWn).toReal / (ramOverZ la' : ℝ)) la = (ramOverZ la : ℝ) * nuStarAt (Xo := T.Q.Xo j) (c := T.Q.c) (depOf T.toCore EX Tp hK) la j := by sorry
