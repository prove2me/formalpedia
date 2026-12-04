-- Prove2me | Theorems.hex_dd.hex_d1.Thm_P2M_GlobalTheory_NL_CrystallineBase_toTW___9eefa58ecc7e
-- name    : P2M_GlobalTheory_NL_CrystallineBase_toTW___9eefa58ecc7e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:18:09.994716+00:00
-- url     : https://prove2.me/theorems/ddd12174-2d4d-524f-908f-64a34c770952
-- title:
--   P2 M Global Theory NL Crystalline Base to TW   9eefa58ecc7e: P2 M Global Theory NL Crystalline Base to TW   9eefa58ecc7e
-- statement:
--   The P2 M Global Theory NL Crystalline Base to TW   9eefa58ecc7e construction uses the P2 M Global Theory NL Crystalline Base to TW   9eefa58ecc7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictJumps.lean#L212-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictJumps.lean#L212-L213

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_NL_CrystallineBase_toTW___9eefa58ecc7e {K K' LL : FinExt l} (hle : K.1 ≤ K'.1) (T : Lt K LL) (b : TW (RW LL) (resLt (K := K) (K' := K') (LL := LL) hle T)) :
    TWmap (φRW LL) T (toTW hle T b) - toTW hle T b = toTW hle T (TWmap (φRW LL) (resLt (K := K) (K' := K') (LL := LL) hle T) b - b) := by sorry

alias «GlobalTheory».«NL».«CrystallineBase».«toTW_φ» := P2M_GlobalTheory_NL_CrystallineBase_toTW___9eefa58ecc7e
