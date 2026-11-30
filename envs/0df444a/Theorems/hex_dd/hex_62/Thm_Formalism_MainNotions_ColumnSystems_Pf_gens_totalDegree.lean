-- Prove2me | Theorems.hex_dd.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_gens_totalDegree
-- name    : Formalism.MainNotions.ColumnSystems.Pf.gens_totalDegree
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:11.677656+00:00
-- url     : https://prove2.me/theorems/dd620eac-ccc8-51bf-8fd3-aacdd0b98d22
-- title:
--   Pf: gens total Degree
-- statement:
--   The Pf construction uses the gens total Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L194-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L194-L225

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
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
open Formalism.MainNotions.G MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] {N r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.gens_totalDegree [NeZero r] (D : BlockData N) (j : Fin D.T.t → ℕ) (jp : ℕ) (hl : D.LevelOK j jp)
    (x : MvPolynomial (BVar N r D.T.t) (KK O)) (hx : x ∈ D.gens O (r := r) j jp) : x.totalDegree ≤ degBound D := by sorry
