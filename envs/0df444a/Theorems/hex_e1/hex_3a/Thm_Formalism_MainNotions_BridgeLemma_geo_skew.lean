-- Prove2me | Theorems.hex_e1.hex_3a.Thm_Formalism_MainNotions_BridgeLemma_geo_skew
-- name    : Formalism.MainNotions.BridgeLemma.geo_skew
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:07.579762+00:00
-- url     : https://prove2.me/theorems/e13a1d0d-b70b-5e5a-bd12-7243f75900d4
-- title:
--   Bridge Lemma: geo skew
-- statement:
--   The Bridge Lemma construction uses the geo skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L70-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L70-L96

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.MainNotions.BridgeLemma.geo_skew (v w : ι → S.V) (h : IsUnit (geoGram v).det)
    (hw : ∀ i, w i ∈ Submodule.span E (Set.range v))
    (hsk : ∀ i k, S.hT (w i) (v k) + S.hT (v i) (w k) = 0) (x y : S.V) :
    S.hT (geoY v w x) y + S.hT x (geoY v w y) = 0 := by sorry
