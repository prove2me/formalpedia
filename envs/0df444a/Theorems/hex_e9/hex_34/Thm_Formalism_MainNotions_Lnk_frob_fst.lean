-- Prove2me | Theorems.hex_e9.hex_34.Thm_Formalism_MainNotions_Lnk_frob_fst
-- name    : Formalism.MainNotions.Lnk.frob_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:33:11.737948+00:00
-- url     : https://prove2.me/theorems/e9346e1d-9b29-55dc-9bb7-9d70a2756b77
-- title:
--   Lnk: frob fst
-- statement:
--   The Lnk construction uses the frob fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FrameCodeOfAdditive.lean#L343-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FrameCodeOfAdditive.lean#L343-L352

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br NumberField
  IsDedekindDomain
variable (D : D7)

theorem Formalism.MainNotions.Lnk.frob_fst {p : ℕ} (h : ZetaZeroFreeRegion.InertK D p) :
    (D.host.cls p = PrimeClass.signal → (frob D p).1 = (1, -1)) ∧
    (D.host.cls p = PrimeClass.inertClass → (frob D p).1 = c0) := by sorry
