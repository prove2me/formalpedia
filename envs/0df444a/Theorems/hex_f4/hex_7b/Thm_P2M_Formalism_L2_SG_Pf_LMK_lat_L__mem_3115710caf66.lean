-- Prove2me | Theorems.hex_f4.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_LMK_lat_L__mem_3115710caf66
-- name    : P2M_Formalism_L2_SG_Pf_LMK_lat_L__mem_3115710caf66
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:28:54.81448+00:00
-- url     : https://prove2.me/theorems/f47bc643-5f7a-5af9-83b3-8129e99d56fa
-- title:
--   P2 M Formalism L2 SG Pf LMK lat L  mem 3115710caf66: P2 M Formalism L2 SG Pf LMK lat L  mem 3115710caf66
-- statement:
--   The P2 M Formalism L2 SG Pf LMK lat L  mem 3115710caf66 construction uses the P2 M Formalism L2 SG Pf LMK lat L  mem 3115710caf66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L1099-L1139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L1099-L1139

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
variable {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)]
    [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]

theorem P2M_Formalism_L2_SG_Pf_LMK_lat_L__mem_3115710caf66 {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (hA : ∀ p, Agree δ M p) (S : C.HidaSetting D.host.E Wp Wq) (hr : S.G.r = D.R.rS) (hg : S.g = Lat.gS D)
    (T T' : ℕ) {m s : ℕ} (hs : 1 ≤ s) (hm : m + s ≤ D.R.rS + 1) (x : D.host.E)
    (hx : ∀ p, x ∈ (pullS M δ T T' (m + s) s p).L') : x ∈ J.LapB D.host.E S.g S.G.r (m + s - s + 1) s := by sorry

alias «Formalism».«L2».«SG».«Pf».«LMK».«lat_L'_mem» := P2M_Formalism_L2_SG_Pf_LMK_lat_L__mem_3115710caf66
