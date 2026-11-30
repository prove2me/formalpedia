-- Prove2me | Theorems.hex_ea.hex_d7.Thm_Formalism_L2_SG_Pf_ptEntry_scale
-- name    : Formalism.L2.SG.Pf.ptEntry_scale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:23.020051+00:00
-- url     : https://prove2.me/theorems/ead7ff65-c233-549f-a3d2-95f0b8a0adef
-- title:
--   Pf: pt Entry scale
-- statement:
--   The Pf construction uses the pt Entry scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L178-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L178-L199

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators
variable {K S : Type} [Field K] [CommRing S]

theorem Formalism.L2.SG.Pf.ptEntry_scale (ι : K →+* S) (g : ℕ → ℕ → K → S) (ρ : ℕ → S) (κ : S) (r : ℕ)
    (H : ∀ a s t x y, 1 ≤ a → a - 1 ≤ x → a - 1 ≤ y → x + y + 1 = 2 * (a - 1) + s → x ≤ r → y ≤ r →
      ¬ (x = r ∧ y = r) → g a s t = ρ x * ρ y * κ * ι t) :
    ∀ (l : List (K × ℕ)) (a i j : ℕ), 1 ≤ a → a - 1 + i ≤ r → a - 1 + j ≤ r → ¬ (a - 1 + i = r ∧ a - 1 + j = r) →
      ptEntry (mapBlocks g a l) i j = ρ (a - 1 + i) * ρ (a - 1 + j) * κ * ι (ptEntry l i j)
  := by sorry
