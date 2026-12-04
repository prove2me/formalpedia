-- Prove2me | Theorems.hex_e6.hex_da.Thm_GlobalTheory_SettingHypotheses_setHyp_of_isTriple_of_galHodge
-- name    : GlobalTheory.SettingHypotheses.setHyp_of_isTriple_of_galHodge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:31:39.442506+00:00
-- url     : https://prove2.me/theorems/e6da6c2c-71f5-51da-83ef-62f12f74bcbe
-- title:
--   Setting Hypotheses: set Hyp of is Triple of gal Hodge
-- statement:
--   The Setting Hypotheses construction uses the set Hyp of is Triple of gal Hodge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SetHypOfIsTripleOfGalHodge.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SetHypOfIsTripleOfGalHodge.lean#L25-L35

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGlIntertwinerOfResidualSpanEqTop
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_98.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneCuspidalUnitaryCharEquivApplySymm
import Definitions.hex_b6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLamTie0OfIsLamTie
import Definitions.hex_b5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumThEmptyNeZero
import Definitions.hex_00.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SettingHypotheses
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}

theorem GlobalTheory.SettingHypotheses.setHyp_of_isTriple_of_galHodge (hC : GlobalTheory.Published.ChebotarevDegreeOne) (D : D7)
    (T : GlobalTheory.RowTie.WDTie D.nd D.naut) (C₀ : Formalism.L2.Host.CharFrame D) (S : GlobalTheory.HeightCounting.CharSide D C₀)
    (hG : GlobalTheory.TripleLocal.GalHodge D T) (h2 : Formalism.MainNotions.BlochKatoReduction.adm2 D) (h : GlobalTheory.Triple.IsTriple D)
    (Z : GlobalTheory.LamTie.LamDat D) (hZ : Z.Ok) (hL : GlobalTheory.LamTie.IsLamTie D.ntw Z)
    (hr : 100 ≤ D.R.r) (hg : ∀ k, 2 * D.R.r ≤ D.host.g k) :
    ∀ i, D.ntw.NonzeroIndexPlace i → SetHyp (bk0 D) i := by sorry
