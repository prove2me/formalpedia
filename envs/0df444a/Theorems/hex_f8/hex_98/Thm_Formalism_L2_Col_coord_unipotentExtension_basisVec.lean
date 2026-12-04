-- Prove2me | Theorems.hex_f8.hex_98.Thm_Formalism_L2_Col_coord_unipotentExtension_basisVec
-- name    : Formalism.L2.Col.coord_unipotentExtension_basisVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:36:10.222711+00:00
-- url     : https://prove2.me/theorems/f898b247-c2b8-53ff-9f66-506ac3fe5f95
-- title:
--   Col: coord unipotent Extension basis Vec
-- statement:
--   The Col construction uses the coord unipotent Extension basis Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L240-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L240-L248

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]

theorem Formalism.L2.Col.coord_unipotentExtension_basisVec {n' c' n c : ℕ} (xj : (Fin n' → k) →ₗ[k] (Fin n → k)) (t : Loc.FC n' c' n c → k) {l s : ℕ}
    (hl : l < n + c) (hs : s < n' + c') :
    Loc.atN (Loc.xx1 xj t (Loc.eN k (n' + c') s)) l =
      if hf : Loc.IsFree n' n c l s then t ⟨(⟨l, hl⟩, ⟨s, hs⟩), hf⟩
      else if s < n' then (if l < n then Loc.atN (xj (Loc.eN k n' s)) l else 0)
      else if l = n + (s - n') then 1 else 0 := by sorry
