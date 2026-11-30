-- Prove2me | Theorems.hex_e9.hex_6c.Thm_Formalism_MainNotions_BridgeLemma_geo_hw
-- name    : Formalism.MainNotions.BridgeLemma.geo_hw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:00.773017+00:00
-- url     : https://prove2.me/theorems/e96c615b-9b36-5d20-92b0-040eae878550
-- title:
--   Bridge Lemma: geo hw
-- statement:
--   The Bridge Lemma construction uses the geo hw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L395-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L395-L401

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}

theorem Formalism.MainNotions.BridgeLemma.geo_hw (F : FlagG S r T) (F' : FlagG S r T') (hj : j ≤ r + 1) (A A' : Matrix (Fin j) (Fin j) E)
    (i : Fin j ⊕ Fin j) : geoW F F' hj A A' i ∈ Submodule.span E (Set.range (geoV F F' hj)) := by sorry
