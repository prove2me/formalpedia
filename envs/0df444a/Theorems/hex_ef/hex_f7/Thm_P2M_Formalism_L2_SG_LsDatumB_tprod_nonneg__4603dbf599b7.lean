-- Prove2me | Theorems.hex_ef.hex_f7.Thm_P2M_Formalism_L2_SG_LsDatumB_tprod_nonneg__4603dbf599b7
-- name    : P2M_Formalism_L2_SG_LsDatumB_tprod_nonneg__4603dbf599b7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:45.290354+00:00
-- url     : https://prove2.me/theorems/eff7131b-d457-52f3-8cd9-0ca52809487a
-- title:
--   P2 M Formalism L2 SG Ls Datum B tprod nonneg  4603dbf599b7: P2 M Formalism L2 SG Ls Datum B tprod nonneg  4603dbf599b7
-- statement:
--   The P2 M Formalism L2 SG Ls Datum B tprod nonneg  4603dbf599b7 construction uses the P2 M Formalism L2 SG Ls Datum B tprod nonneg  4603dbf599b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumBPf.lean#L206-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumBPf.lean#L206-L210

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_18.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBAt
import Definitions.hex_cf.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FormHermitianPositive
import Definitions.hex_cf.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumB
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem P2M_Formalism_L2_SG_LsDatumB_tprod_nonneg__4603dbf599b7 {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ ∏' i, f i := by sorry

alias «Formalism».«L2».«SG».«LsDatumB».«tprod_nonneg'» := P2M_Formalism_L2_SG_LsDatumB_tprod_nonneg__4603dbf599b7
