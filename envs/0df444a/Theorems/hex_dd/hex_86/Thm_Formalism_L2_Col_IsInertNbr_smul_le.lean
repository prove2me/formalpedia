-- Prove2me | Theorems.hex_dd.hex_86.Thm_Formalism_L2_Col_IsInertNbr_smul_le
-- name    : Formalism.L2.Col.IsInertNbr.smul_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:23.977454+00:00
-- url     : https://prove2.me/theorems/dd86bec7-62c6-5eba-86f3-f2f20878c625
-- title:
--   Is Inert Nbr: smul le
-- statement:
--   The Is Inert Nbr construction uses the smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInert.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInert.lean#L39-L56

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.IsInertNbr.smul_le {P : Ideal (𝓞 E)} {s : List ℕ} {N N' : Submodule (𝓞 E) (Sp E n)}
    (h : IsInertNbr P s N N') : (P ^ s.sum) • N ≤ N' ∧ (P ^ s.sum) • N' ≤ N := by sorry
