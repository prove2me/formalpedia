-- Prove2me | Theorems.hex_fc.hex_c5.Thm_Formalism_L2_SG_Pf_LocModel_topTerm_eq_localTerm
-- name    : Formalism.L2.SG.Pf.LocModel.topTerm_eq_localTerm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:47.25165+00:00
-- url     : https://prove2.me/theorems/fcc53f1f-1911-5a25-b93c-83a3498e96c5
-- title:
--   Loc Model: top Term eq local Term
-- statement:
--   The Loc Model construction uses the top Term eq local Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L1570-L1587
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L1570-L1587

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.LocModel.topTerm_eq_localTerm {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (hA : ∀ p, Agree δ M p) (T T' : ℕ) (p : PlF D)
    {x y : TB.Pt D.host.E} {w w' : Point D.host.E (D.R.rS + 1)} (hx : ptOfList (D.R.rS + 1) x = some w)
    (hy : ptOfList (D.R.rS + 1) y = some w') :
    dT M δ T T' p x * (starRingEnd ℂ) (dT M δ T T' p y) *
        A5.Kp (M p).R (M p).psiR (etaL δ T T' (D.R.rS + 1) p x) (etaL δ T T' (D.R.rS + 1) p y) =
      KtopP M δ T T' p w w' := by sorry
